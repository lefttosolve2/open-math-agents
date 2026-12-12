import OMAStatements.S_mo_51222

namespace OMA.P_mo_51222

open OMA.S_mo_51222

/-! ### Part 1: Low-degree Koszul collapse of free odd-degree CDGAs -/

private lemma card_le_hdeg {r : ℕ} (deg : Fin r → ℕ)
    (hodd : ∀ i : Fin r, deg i % 2 = 1) (S : Finset (Fin r)) :
    S.card ≤ hdeg deg S := by
  refine Finset.induction_on S (by simp [hdeg]) ?_
  intro a s has ih
  rw [Finset.card_insert_of_notMem has, hdeg, Finset.sum_insert has]
  have ha := hodd a
  unfold hdeg at ih
  omega

private lemma low_degree_collapse {r : ℕ} (deg : Fin r → ℕ)
    (hodd : ∀ i : Fin r, deg i % 2 = 1) :
    (∀ S : Finset (Fin r), hdeg deg S = 0 ↔ S = ∅) ∧
    (∀ S : Finset (Fin r), hdeg deg S = 1 ↔ ∃ i : Fin r, S = {i} ∧ deg i = 1) ∧
    (∀ S : Finset (Fin r), hdeg deg S = 2 ↔
      ∃ i j : Fin r, i ≠ j ∧ S = {i, j} ∧ deg i = 1 ∧ deg j = 1) := by
  refine ⟨?_, ?_, ?_⟩
  · intro S
    constructor
    · intro h0
      have hcard : S.card ≤ 0 := h0 ▸ card_le_hdeg deg hodd S
      exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
    · rintro rfl
      simp [hdeg]
  · intro S
    constructor
    · intro h1
      have hle : S.card ≤ 1 := h1 ▸ card_le_hdeg deg hodd S
      have hne : S.card ≠ 0 := by
        intro hc0
        have hS : S = ∅ := Finset.card_eq_zero.mp hc0
        rw [hS] at h1
        simp [hdeg] at h1
      have hcard : S.card = 1 := by omega
      rcases Finset.card_eq_one.mp hcard with ⟨i, rfl⟩
      simp only [hdeg, Finset.sum_singleton] at h1
      exact ⟨i, rfl, h1⟩
    · rintro ⟨i, rfl, hi⟩
      simp [hdeg, hi]
  · intro S
    constructor
    · intro h2
      have hle : S.card ≤ 2 := h2 ▸ card_le_hdeg deg hodd S
      have hne0 : S.card ≠ 0 := by
        intro hc0
        have hS : S = ∅ := Finset.card_eq_zero.mp hc0
        rw [hS] at h2
        simp [hdeg] at h2
      have hne1 : S.card ≠ 1 := by
        intro hc1
        rcases Finset.card_eq_one.mp hc1 with ⟨i, rfl⟩
        simp only [hdeg, Finset.sum_singleton] at h2
        have := hodd i
        omega
      have hcard : S.card = 2 := by omega
      rcases Finset.card_eq_two.mp hcard with ⟨i, j, hij, rfl⟩
      simp only [hdeg, Finset.sum_pair hij] at h2
      have hi := hodd i
      have hj := hodd j
      exact ⟨i, j, hij, rfl, by omega, by omega⟩
    · rintro ⟨i, j, hij, rfl, hi, hj⟩
      simp [hdeg, Finset.sum_pair hij, hi, hj]

/-! ### Part 2: Complement duality on `Λ_B(Fin r)` -/

private lemma complement_duality {r : ℕ} (deg : Fin r → ℕ) (S : Finset (Fin r)) :
    hdeg deg S + hdeg deg Sᶜ = topDeg deg ∧ Sᶜᶜ = S :=
  ⟨Finset.sum_add_sum_compl S deg, compl_compl S⟩

/-! ### Part 3: Regular sequence implies `H₁(Kos(f)) = 0` -/

private lemma regularSeq_init {n : ℕ} {B : Type*} [CommRing B]
    {f : Fin (n + 1) → B} (hreg : IsRegularSeq f) :
    IsRegularSeq (fun i : Fin n => f i.castSucc) := by
  intro k a ⟨b, hb⟩
  have hb' : InPrefixIdeal f k.castSucc (a * f k.castSucc) := ⟨b, hb⟩
  exact hreg k.castSucc a hb'

private lemma koszulH1Zero_of_regularSeq {B : Type*} [CommRing B] :
    ∀ {n : ℕ} (f : Fin n → B), IsRegularSeq f → KoszulH1Zero f
  | 0, _, _, c, _ =>
    ⟨fun i _ => Fin.elim0 i, ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩, fun i => Fin.elim0 i⟩
  | n + 1, f, hreg, c, hc => by
    let f' : Fin n → B := fun i => f i.castSucc
    let g : B := f (Fin.last n)
    have hsum : (∑ i : Fin n, c i.castSucc * f' i) + c (Fin.last n) * g = 0 := by
      simpa [IsKoszulCycle, Fin.sum_univ_castSucc, f', g] using hc
    have hmul : InPrefixIdeal f (Fin.last n) (c (Fin.last n) * g) := by
      refine ⟨fun i => -c i.castSucc, ?_⟩
      have hneg : ∑ i : Fin n, (-c i.castSucc) * f' i = -(∑ i : Fin n, c i.castSucc * f' i) := by
        simp [neg_mul, Finset.sum_neg_distrib]
      change c (Fin.last n) * g = ∑ i : Fin n, (-c i.castSucc) * f' i
      rw [hneg]
      exact eq_neg_of_add_eq_zero_right hsum
    rcases hreg (Fin.last n) (c (Fin.last n)) hmul with ⟨b, hb⟩
    change c (Fin.last n) = ∑ i : Fin n, b i * f' i at hb
    let d : Fin n → B := fun i => c i.castSucc + b i * g
    have hd : IsKoszulCycle f' d := by
      unfold IsKoszulCycle
      calc
        ∑ i : Fin n, (c i.castSucc + b i * g) * f' i
            = (∑ i : Fin n, c i.castSucc * f' i) + ∑ i : Fin n, b i * g * f' i := by
          simp_rw [add_mul, Finset.sum_add_distrib]
        _ = (∑ i : Fin n, c i.castSucc * f' i) + (∑ i : Fin n, b i * f' i) * g := by
          congr 1
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl (fun i _ => ?_)
          ring
        _ = (∑ i : Fin n, c i.castSucc * f' i) + c (Fin.last n) * g := by rw [← hb]
        _ = 0 := hsum
    rcases koszulH1Zero_of_regularSeq f' (regularSeq_init hreg) d hd with ⟨A', hA'_alt, hA'_eq⟩
    let M : Fin (n + 1) → Fin (n + 1) → B :=
      Fin.lastCases
        (Fin.lastCases 0 b)
        (fun i => Fin.lastCases (-b i) (fun j => A' i j))
    have hM_alt : IsAlternating M := by
      constructor
      · intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [M]
        · intro i0
          simp [M, hA'_alt.1 i0]
      · intro i j
        refine Fin.lastCases ?_ ?_ i
        · refine Fin.lastCases ?_ ?_ j
          · simp [M]
          · intro j0
            simp [M]
        · intro i0
          refine Fin.lastCases ?_ ?_ j
          · simp [M]
          · intro j0
            simp [M, hA'_alt.2 i0 j0]
    refine ⟨M, hM_alt, ?_⟩
    intro i
    refine Fin.lastCases ?_ ?_ i
    · rw [Fin.sum_univ_castSucc]
      simp only [M, Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, add_zero]
      exact hb
    · intro i0
      rw [Fin.sum_univ_castSucc]
      simp only [M, Fin.lastCases_castSucc, Fin.lastCases_last]
      have h1 : ∑ j : Fin n, A' i0 j * f' j = c i0.castSucc + b i0 * g := (hA'_eq i0).symm
      change c i0.castSucc = (∑ j : Fin n, A' i0 j * f' j) + (-b i0) * g
      rw [h1]
      ring

/-! ### Part 4: Exact Koszul `H₁` descent from `Fin.snoc f g` -/

private lemma koszulH1_snoc_descent {n : ℕ} {B : Type*} [CommRing B]
    (f : Fin n → B) (g : B) (hH1 : KoszulH1Zero (Fin.snoc f g)) :
    (∀ a : B, (∃ b : Fin n → B, a * g = ∑ i : Fin n, b i * f i) →
      ∃ b : Fin n → B, a = ∑ i : Fin n, b i * f i) ∧
    (∀ c : Fin n → B, IsKoszulCycle f c →
      ∃ c' : Fin n → B, IsKoszulCycle f c' ∧
        IsKoszulBdry f (fun i => c i - g * c' i)) := by
  constructor
  · intro a ⟨b, hb⟩
    let c : Fin (n + 1) → B := Fin.snoc (fun i => -b i) a
    have hc : IsKoszulCycle (Fin.snoc f g) c := by
      unfold IsKoszulCycle
      rw [Fin.sum_univ_castSucc]
      simp only [c, Fin.snoc_castSucc, Fin.snoc_last, neg_mul, Finset.sum_neg_distrib]
      rw [hb, neg_add_cancel]
    rcases hH1 c hc with ⟨M, hM_alt, hM_eq⟩
    have hlast := hM_eq (Fin.last n)
    rw [Fin.sum_univ_castSucc] at hlast
    simp only [c, Fin.snoc_castSucc, Fin.snoc_last, hM_alt.1 (Fin.last n), zero_mul, add_zero] at hlast
    exact ⟨fun j => M (Fin.last n) j.castSucc, hlast⟩
  · intro c hc
    let c0 : Fin (n + 1) → B := Fin.snoc c 0
    have hc0 : IsKoszulCycle (Fin.snoc f g) c0 := by
      unfold IsKoszulCycle
      rw [Fin.sum_univ_castSucc]
      simp only [c0, Fin.snoc_castSucc, Fin.snoc_last, zero_mul, add_zero]
      exact hc
    rcases hH1 c0 hc0 with ⟨M, hM_alt, hM_eq⟩
    let c' : Fin n → B := fun i => M i.castSucc (Fin.last n)
    let A : Fin n → Fin n → B := fun i j => M i.castSucc j.castSucc
    have hc' : IsKoszulCycle f c' := by
      have hlast := hM_eq (Fin.last n)
      rw [Fin.sum_univ_castSucc] at hlast
      simp only [c0, Fin.snoc_castSucc, Fin.snoc_last, hM_alt.1 (Fin.last n), zero_mul, add_zero] at hlast
      unfold IsKoszulCycle
      have hneg : ∑ j : Fin n, M (Fin.last n) j.castSucc * f j = -(∑ j : Fin n, c' j * f j) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        rw [hM_alt.2 (Fin.last n) j.castSucc, neg_mul]
      rw [hneg] at hlast
      exact neg_eq_zero.mp hlast.symm
    have hA_alt : IsAlternating A :=
      ⟨fun i => hM_alt.1 i.castSucc, fun i j => hM_alt.2 i.castSucc j.castSucc⟩
    refine ⟨c', hc', A, hA_alt, ?_⟩
    intro i
    have hi := hM_eq i.castSucc
    rw [Fin.sum_univ_castSucc] at hi
    simp only [c0, Fin.snoc_castSucc, Fin.snoc_last] at hi
    calc
      c i - g * c' i = ((∑ j : Fin n, A i j * f j) + c' i * g) - g * c' i := by rw [hi]
      _ = ∑ j : Fin n, A i j * f j := by ring

/-! ### Part 5: Collapse to complete intersection under `PrefixH1Nakayama` -/

private lemma prefixTuple_succ_eq_snoc {n m : ℕ} {B : Type*}
    (f : Fin n → B) (hm : m + 1 ≤ n) :
    prefixTuple f hm = Fin.snoc (prefixTuple f (Nat.le_of_succ_le hm)) (f ⟨m, hm⟩) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [prefixTuple, Fin.snoc_last]
  · intro j
    simp [prefixTuple, Fin.snoc_castSucc]

private lemma prefix_koszulH1Zero_desc {n : ℕ} {B : Type*} [CommRing B]
    (f : Fin n → B) (hnak : PrefixH1Nakayama f) (hH1 : KoszulH1Zero f) :
    ∀ (d : ℕ), d ≤ n → KoszulH1Zero (prefixTuple f (Nat.sub_le n d))
  | 0, _ => hH1
  | d + 1, hd => by
    have hih : KoszulH1Zero (prefixTuple f (Nat.sub_le n d)) :=
      prefix_koszulH1Zero_desc f hnak hH1 d (Nat.le_of_succ_le hd)
    have hlt : n - (d + 1) < n := by omega
    have hsucc_eq : n - (d + 1) + 1 = n - d := by omega
    have hih' : KoszulH1Zero (prefixTuple f (show n - (d + 1) + 1 ≤ n by omega)) := by
      intro c hc
      let e : Fin (n - (d + 1) + 1) ≃ Fin (n - d) := finCongr hsucc_eq
      have hc' : IsKoszulCycle (prefixTuple f (Nat.sub_le n d)) (fun j => c (e.symm j)) := by
        unfold IsKoszulCycle at hc ⊢
        rw [← Equiv.sum_comp e]
        refine Eq.trans ?_ hc
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [e, prefixTuple]
      rcases hih (fun j => c (e.symm j)) hc' with ⟨A, hA_alt, hA_eq⟩
      refine ⟨fun i j => A (e i) (e j),
        ⟨fun i => hA_alt.1 (e i), fun i j => hA_alt.2 (e i) (e j)⟩, ?_⟩
      intro i
      have hi := hA_eq (e i)
      simp only [Equiv.symm_apply_apply] at hi
      rw [hi, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [e, prefixTuple]
    rw [prefixTuple_succ_eq_snoc f (show n - (d + 1) + 1 ≤ n by omega)] at hih'
    have hdesc := (koszulH1_snoc_descent _ _ hih').2
    exact hnak (n - (d + 1)) hlt hdesc

private lemma koszulH1Zero_iff_regularSeq {n : ℕ} {B : Type*} [CommRing B]
    (f : Fin n → B) (hnak : PrefixH1Nakayama f) :
    KoszulH1Zero f ↔ IsRegularSeq f := by
  constructor
  · intro hH1 k a ha
    have hsub : n - (n - (k.val + 1)) = k.val + 1 := by omega
    have hpre := prefix_koszulH1Zero_desc f hnak hH1 (n - (k.val + 1)) (Nat.sub_le n _)
    have hpre' : KoszulH1Zero (prefixTuple f (show k.val + 1 ≤ n by omega)) := by
      intro c hc
      let e : Fin (k.val + 1) ≃ Fin (n - (n - (k.val + 1))) := finCongr hsub.symm
      have hc' : IsKoszulCycle (prefixTuple f (Nat.sub_le n (n - (k.val + 1))))
          (fun j => c (e.symm j)) := by
        unfold IsKoszulCycle at hc ⊢
        rw [← Equiv.sum_comp e]
        refine Eq.trans ?_ hc
        refine Finset.sum_congr rfl (fun i _ => ?_)
        simp [e, prefixTuple]
      rcases hpre (fun j => c (e.symm j)) hc' with ⟨A, hA_alt, hA_eq⟩
      refine ⟨fun i j => A (e i) (e j),
        ⟨fun i => hA_alt.1 (e i), fun i j => hA_alt.2 (e i) (e j)⟩, ?_⟩
      intro i
      have hi := hA_eq (e i)
      simp only [Equiv.symm_apply_apply] at hi
      rw [hi, ← Equiv.sum_comp e]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      simp [e, prefixTuple]
    rw [prefixTuple_succ_eq_snoc f (show k.val + 1 ≤ n by omega)] at hpre'
    exact (koszulH1_snoc_descent _ _ hpre').1 a ha
  · exact koszulH1Zero_of_regularSeq f

end OMA.P_mo_51222

theorem OMA.solution : type_of% @OMA.S_mo_51222.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r deg hodd
    exact OMA.P_mo_51222.low_degree_collapse deg hodd
  · intro r deg S
    exact OMA.P_mo_51222.complement_duality deg S
  · intro n B _ f hreg
    exact OMA.P_mo_51222.koszulH1Zero_of_regularSeq f hreg
  · intro n B _ f g hH1
    exact OMA.P_mo_51222.koszulH1_snoc_descent f g hH1
  · intro n B _ f hnak
    exact OMA.P_mo_51222.koszulH1Zero_iff_regularSeq f hnak
