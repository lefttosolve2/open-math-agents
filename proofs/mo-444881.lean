import OMAStatements.S_mo_444881

open scoped BigOperators

namespace OMA.P_mo_444881

open OMA.S_mo_444881

/-! ### Section 1: Elementary Field & Linear-Operator Helpers -/

private lemma field_mul_sum {F : Type} [Field F] {α : Type}
    (s : Finset α) (a : F) (g : α → F) :
    a * ∑ x ∈ s, g x = ∑ x ∈ s, a * g x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons x s hx ih =>
    rw [Finset.sum_cons, Finset.sum_cons, mul_add, ih]

private lemma isLinearOp_zero {F : Type} [Field F]
    {T : QSeries F → QSeries F} (hT : IsLinearOp T) :
    T (fun _ => 0) = fun _ => 0 := by
  have h := hT.2 0 (fun _ => 0)
  have hz : (fun _ : ℕ => (0 : F) * 0) = fun _ => (0 : F) := by
    funext k
    exact zero_mul 0
  rw [hz] at h
  funext k
  have hk := congrFun h k
  rw [zero_mul] at hk
  exact hk

private lemma isLinearOp_sum {F : Type} [Field F] {α : Type}
    {T : QSeries F → QSeries F} (hT : IsLinearOp T)
    (s : Finset α) (c : α → F) (f : α → QSeries F) :
    T (fun k => ∑ x ∈ s, c x * f x k) = fun k => ∑ x ∈ s, c x * T (f x) k := by
  induction s using Finset.cons_induction with
  | empty =>
    simpa using isLinearOp_zero hT
  | cons x s hx ih =>
    have hsplit : (fun k => ∑ y ∈ Finset.cons x s hx, c y * f y k) =
        fun k => (c x * f x k) + ∑ y ∈ s, c y * f y k := by
      funext k
      exact Finset.sum_cons (f := fun y => c y * f y k) hx
    rw [hsplit, hT.1, hT.2, ih]
    funext k
    exact (Finset.sum_cons (f := fun y => c y * T (f y) k) hx).symm

/-! ### Section 2: Hecke-Eigenvalue Separation Theorem -/

private lemma eigenforms_linIndep_aux {r : ℕ} {F : Type} [Field F]
    (T : ℕ → QSeries F → QSeries F)
    (f : Fin r → QSeries F) (lam : Fin r → ℕ → F)
    (hT : ∀ n, 1 ≤ n → IsLinearOp (T n))
    (heig : ∀ i, IsNormalizedEigenform T (f i) (lam i))
    (hsep : ∀ i j, i ≠ j → ∃ n, 1 ≤ n ∧ lam i n ≠ lam j n) :
    ∀ (m : ℕ) (S : Finset (Fin r)) (c : Fin r → F),
      S.card = m →
      (∀ k : ℕ, ∑ i ∈ S, c i * f i k = 0) →
      ∀ i ∈ S, c i = 0 := by
  intro m
  induction m with
  | zero =>
    intro S c hcard _ i hi
    exact absurd (Finset.card_eq_zero.mp hcard ▸ hi) (Finset.notMem_empty i)
  | succ m ih =>
    intro S c hcard hsum i₀ hi₀
    classical
    have hcard_erase : (S.erase i₀).card = m := by
      have h := Finset.card_erase_of_mem hi₀
      omega
    have hother : ∀ j ∈ S.erase i₀, c j = 0 := by
      intro j₀ hj₀
      have hj₀_ne : j₀ ≠ i₀ := (Finset.mem_erase.mp hj₀).1
      rcases hsep j₀ i₀ hj₀_ne with ⟨n, hn, hlam_ne⟩
      let c' : Fin r → F := fun i => (lam i n - lam i₀ n) * c i
      have hsum' : ∀ k : ℕ, ∑ i ∈ S.erase i₀, c' i * f i k = 0 := by
        intro k
        have hTlin := isLinearOp_sum (hT n hn) S c f
        have hzero : (fun k => ∑ i ∈ S, c i * f i k) = fun _ => 0 := funext hsum
        rw [hzero, isLinearOp_zero (hT n hn)] at hTlin
        have h1 : ∑ i ∈ S, c i * (lam i n * f i k) = 0 := by
          have hk := (congrFun hTlin k).symm
          refine Eq.trans ?_ hk
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [(heig i).2 n hn]
        have h2 : ∑ i ∈ S, lam i₀ n * (c i * f i k) = 0 := by
          rw [← field_mul_sum, hsum k, mul_zero]
        have hsub : ∑ i ∈ S, c' i * f i k = 0 := by
          have hterm : ∀ i ∈ S, c' i * f i k =
              c i * (lam i n * f i k) + -(lam i₀ n * (c i * f i k)) := by
            intro i _
            change (lam i n - lam i₀ n) * c i * f i k = _
            rw [sub_eq_add_neg, add_mul, add_mul, neg_mul, neg_mul]
            congr 1
            · rw [mul_assoc, mul_left_comm (lam i n) (c i) (f i k)]
            · rw [mul_assoc]
          rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_neg_distrib,
            h1, h2, add_neg_cancel]
        have hsplit := Finset.add_sum_erase S (fun i => c' i * f i k) hi₀
        have hi0_term : c' i₀ * f i₀ k = 0 := by
          change (lam i₀ n - lam i₀ n) * c i₀ * f i₀ k = 0
          rw [sub_self, zero_mul, zero_mul]
        rw [hi0_term, zero_add] at hsplit
        exact hsplit.trans hsub
      have hc'j₀ : c' j₀ = 0 := ih (S.erase i₀) c' hcard_erase hsum' j₀ hj₀
      change (lam j₀ n - lam i₀ n) * c j₀ = 0 at hc'j₀
      have hdiff_ne : lam j₀ n - lam i₀ n ≠ 0 := sub_ne_zero.mpr hlam_ne
      rcases mul_eq_zero.mp hc'j₀ with h | h
      · exact absurd h hdiff_ne
      · exact h
    have hsplit1 := Finset.add_sum_erase S (fun i => c i * f i 1) hi₀
    have herase0 : ∑ i ∈ S.erase i₀, c i * f i 1 = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hother j hj, zero_mul]
    rw [herase0, add_zero, hsum 1, (heig i₀).1, mul_one] at hsplit1
    exact hsplit1

private lemma eigenforms_linIndep {r : ℕ} {F : Type} [Field F]
    (T : ℕ → QSeries F → QSeries F)
    (f : Fin r → QSeries F) (lam : Fin r → ℕ → F)
    (hT : ∀ n, 1 ≤ n → IsLinearOp (T n))
    (heig : ∀ i, IsNormalizedEigenform T (f i) (lam i))
    (hsep : ∀ i j, i ≠ j → ∃ n, 1 ≤ n ∧ lam i n ≠ lam j n) :
    LinIndepQSeries f := by
  intro c hsum i
  exact eigenforms_linIndep_aux T f lam hT heig hsep (Finset.univ : Finset (Fin r)).card
    Finset.univ c rfl hsum i (Finset.mem_univ i)

/-! ### Section 3: Exact Congruence Dichotomies -/

private lemma cusp_eigenforms_dichotomy {r : ℕ} {F : Type} [Field F]
    (T : ℕ → QSeries F → QSeries F) (f : Fin r → QSeries F)
    (hT : ∀ n, 1 ≤ n → IsLinearOp (T n))
    (hcusp : ∀ i, f i 0 = 0 ∧ IsNormalizedEigenform T (f i) (f i)) :
    LinIndepQSeries f ↔ ∀ i j, i ≠ j → ∃ n, 1 ≤ n ∧ f i n ≠ f j n := by
  constructor
  · intro hli i j hij
    classical
    by_contra h
    have heq_pos : ∀ n, 1 ≤ n → f i n = f j n := by
      intro n hn
      by_contra hne
      exact h ⟨n, hn, hne⟩
    have heq_all : ∀ k, f i k = f j k := by
      intro k
      cases k with
      | zero => rw [(hcusp i).1, (hcusp j).1]
      | succ m => exact heq_pos (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    let c : Fin r → F := fun t => if t = i then 1 else if t = j then -1 else 0
    have hsum : ∀ k, ∑ t : Fin r, c t * f t k = 0 := by
      intro k
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin r))
        (fun t => c t * f t k) (Finset.mem_univ i)
      have hj_mem : j ∈ (Finset.univ : Finset (Fin r)).erase i :=
        Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have h2 := Finset.add_sum_erase ((Finset.univ : Finset (Fin r)).erase i)
        (fun t => c t * f t k) hj_mem
      have hrest : ∑ t ∈ ((Finset.univ : Finset (Fin r)).erase i).erase j, c t * f t k = 0 := by
        refine Finset.sum_eq_zero fun t ht => ?_
        have htj : t ≠ j := (Finset.mem_erase.mp ht).1
        have hti : t ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp ht).2).1
        simp [c, hti, htj]
      rw [hrest, add_zero] at h2
      rw [← h1, ← h2]
      simp [c, hij.symm, heq_all k]
    have hci : c i = 0 := hli c hsum i
    simp [c] at hci
  · intro hsep
    exact eigenforms_linIndep T f f hT (fun i => (hcusp i).2) hsep

private lemma eisenstein_cusp_dichotomy {F : Type} [Field F] (E f : QSeries F)
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) (heq : ∀ n, 1 ≤ n → E n = f n) :
    ¬ LinIndepQSeries (fun i : Fin 2 => if i = 0 then E else f) ↔ E 0 = 0 := by
  have hsum2 : ∀ (g : Fin 2 → F), ∑ i : Fin 2, g i = g 0 + g 1 := by
    intro g
    have huniv : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
    rw [huniv]
    simp [Finset.sum_insert, Finset.sum_singleton]
  constructor
  · intro hnot
    by_contra hE0
    apply hnot
    intro c hsum i
    have hk0 := hsum 0
    rw [hsum2] at hk0
    simp [hf0] at hk0
    have hc0 : c 0 = 0 := by
      rcases hk0 with h | h
      · exact h
      · exact absurd h hE0
    have hk1 := hsum 1
    rw [hsum2] at hk1
    simp [hc0, hf1] at hk1
    match i with
    | ⟨0, _⟩ => exact hc0
    | ⟨1, _⟩ => exact hk1
  · intro hE0 hli
    let c : Fin 2 → F := fun i => if i = 0 then 1 else -1
    have hsum : ∀ k, ∑ i : Fin 2, c i * (if i = 0 then E else f) k = 0 := by
      intro k
      rw [hsum2]
      cases k with
      | zero => simp [c, hE0, hf0]
      | succ m =>
        have hm := heq (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
        simp [c, hm]
    have hc0 := hli c hsum 0
    simp [c] at hc0

/-! ### Section 4: Arithmetic Congruence-Modulus Criterion -/

private lemma nat_dvd_natAbs_iff {p : ℕ} {z : ℤ} :
    p ∣ z.natAbs ↔ (p : ℤ) ∣ z := by
  constructor
  · rintro ⟨k, hk⟩
    rcases Int.natAbs_eq z with hz | hz
    · refine ⟨(k : ℤ), ?_⟩
      omega
    · refine ⟨-(k : ℤ), ?_⟩
      rw [Int.mul_neg, ← Int.natCast_mul, ← hk]
      omega
  · rintro ⟨k, hk⟩
    refine ⟨k.natAbs, ?_⟩
    have : z.natAbs = ((p : ℤ) * k).natAbs := congrArg Int.natAbs hk
    rw [this, Int.natAbs_mul, Int.natAbs_natCast]

private lemma field_intCast_mul {F : Type} [Field F] (a b : ℤ) :
    ((a * b : ℤ) : F) = (a : F) * (b : F) := by
  have hnat : ∀ n : ℕ, (((n : ℤ) * b : ℤ) : F) = ((n : ℤ) : F) * (b : F) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hstep : (((n + 1 : ℕ) : ℤ) * b) = ((n : ℤ) * b) + b := by
        rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul]
      rw [hstep, Int.cast_add, ih, Int.natCast_add, Int.natCast_one, Int.cast_add, Int.cast_one,
        add_mul, one_mul]
  cases a with
  | ofNat n => exact hnat n
  | negSucc n =>
    have hneg : (Int.negSucc n * b) = -(((n + 1 : ℕ) : ℤ) * b) := by
      rw [Int.negSucc_eq, Int.neg_mul]
      rfl
    have hneg_a : (Int.negSucc n : ℤ) = -((n + 1 : ℕ) : ℤ) := Int.negSucc_eq n
    rw [hneg, Int.cast_neg, hnat (n + 1), hneg_a, Int.cast_neg, neg_mul]

private lemma nat_bezout :
    ∀ (b a : ℕ), ∃ x y : ℤ, (Nat.gcd a b : ℤ) = x * (a : ℤ) + y * (b : ℤ) := by
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    intro a
    cases b with
    | zero =>
      refine ⟨1, 0, ?_⟩
      simp
    | succ b' =>
      have hlt : a % (b' + 1) < b' + 1 := Nat.mod_lt a (Nat.succ_pos b')
      rcases ih (a % (b' + 1)) hlt (b' + 1) with ⟨x, y, hxy⟩
      have hgcd : Nat.gcd a (b' + 1) = Nat.gcd (b' + 1) (a % (b' + 1)) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      have hmod : ((a % (b' + 1) : ℕ) : ℤ) =
          (a : ℤ) - ((a / (b' + 1) : ℕ) : ℤ) * ((b' + 1 : ℕ) : ℤ) := by
        have hdiv : ((a / (b' + 1) : ℕ) : ℤ) * ((b' + 1 : ℕ) : ℤ) +
            ((a % (b' + 1) : ℕ) : ℤ) = (a : ℤ) := by
          rw [← Int.natCast_mul, ← Int.natCast_add, Nat.mul_comm, Nat.div_add_mod]
        omega
      refine ⟨y, x - y * ((a / (b' + 1) : ℕ) : ℤ), ?_⟩
      rw [hgcd, hxy, hmod]
      rw [Int.mul_sub, Int.sub_mul]
      have hassoc : y * (((a / (b' + 1) : ℕ) : ℤ) * ((b' + 1 : ℕ) : ℤ)) =
          y * ((a / (b' + 1) : ℕ) : ℤ) * ((b' + 1 : ℕ) : ℤ) := (Int.mul_assoc _ _ _).symm
      rw [hassoc]
      omega

private lemma int_cast_eq_zero_imp_dvd {F : Type} [Field F] {p : ℕ}
    (hp : Nat.Prime p) (hpF : (p : F) = 0) {z : ℤ} (hzF : (z : F) = 0) :
    (p : ℤ) ∣ z := by
  by_contra hndvd
  have hndvd_nat : ¬ p ∣ z.natAbs := fun h => hndvd (nat_dvd_natAbs_iff.mp h)
  have hgcd : Nat.gcd p z.natAbs = 1 := by
    rcases hp.eq_one_or_self_of_dvd (Nat.gcd p z.natAbs) (Nat.gcd_dvd_left p z.natAbs) with h | h
    · exact h
    · exfalso
      apply hndvd_nat
      rw [← h]
      exact Nat.gcd_dvd_right p z.natAbs
  rcases nat_bezout z.natAbs p with ⟨x, y, hbez⟩
  rw [hgcd] at hbez
  have hnatAbs_cast : ((z.natAbs : ℤ) : F) = 0 := by
    rcases Int.natAbs_eq z with h | h
    · rw [← h]
      exact hzF
    · have h' : (z.natAbs : ℤ) = -z := by omega
      rw [h', Int.cast_neg, hzF, neg_zero]
  have h1 : ((1 : ℤ) : F) = 0 := by
    change (((1 : ℕ) : ℤ) : F) = 0
    rw [hbez, Int.cast_add, field_intCast_mul, field_intCast_mul, Int.cast_natCast, hpF, mul_zero,
      hnatAbs_cast, mul_zero, add_zero]
  rw [Int.cast_one] at h1
  exact one_ne_zero h1

private lemma dvd_pairCongruenceMod_iff (f g : QSeries ℤ) (S : List ℕ) (p : ℕ) :
    p ∣ pairCongruenceMod f g S ↔ ∀ n ∈ S, p ∣ (f n - g n).natAbs := by
  induction S with
  | nil =>
    simp [pairCongruenceMod]
  | cons a t ih =>
    simp only [pairCongruenceMod, List.foldr_cons, Nat.dvd_gcd_iff, List.mem_cons,
      forall_eq_or_imp]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1, ih.mp h2⟩, fun ⟨h1, h2⟩ => ⟨h1, ih.mpr h2⟩⟩

private lemma pairCongruenceMod_comm (f g : QSeries ℤ) (S : List ℕ) :
    pairCongruenceMod f g S = pairCongruenceMod g f S := by
  induction S with
  | nil => rfl
  | cons a t ih =>
    simp only [pairCongruenceMod, List.foldr_cons]
    have habs : (f a - g a).natAbs = (g a - f a).natAbs := by
      have : f a - g a = -(g a - f a) := by omega
      rw [this, Int.natAbs_neg]
    rw [habs]
    exact congrArg (Nat.gcd (g a - f a).natAbs) ih

private lemma pairCongruenceMod_dvd_congruenceModulus {r : ℕ}
    (f : Fin r → QSeries ℤ) (S : List ℕ) {i j : Fin r} (hij : i ≠ j) :
    pairCongruenceMod (f i) (f j) S ∣ congruenceModulus f S := by
  have hlt_or : i.val < j.val ∨ j.val < i.val := by
    have : i.val ≠ j.val := fun h => hij (Fin.ext h)
    omega
  rcases hlt_or with hlt | hlt
  · have h1 : pairCongruenceMod (f i) (f j) S ∣
        ∏ j' : Fin r, if i.val < j'.val then pairCongruenceMod (f i) (f j') S else 1 := by
      have hm := Finset.dvd_prod_of_mem
        (fun j' : Fin r => if i.val < j'.val then pairCongruenceMod (f i) (f j') S else 1)
        (Finset.mem_univ j)
      simpa [hlt] using hm
    have h2 : (∏ j' : Fin r, if i.val < j'.val then pairCongruenceMod (f i) (f j') S else 1) ∣
        congruenceModulus f S :=
      Finset.dvd_prod_of_mem
        (fun i' : Fin r => ∏ j' : Fin r,
          if i'.val < j'.val then pairCongruenceMod (f i') (f j') S else 1)
        (Finset.mem_univ i)
    exact Nat.dvd_trans h1 h2
  · rw [pairCongruenceMod_comm]
    have h1 : pairCongruenceMod (f j) (f i) S ∣
        ∏ i' : Fin r, if j.val < i'.val then pairCongruenceMod (f j) (f i') S else 1 := by
      have hm := Finset.dvd_prod_of_mem
        (fun i' : Fin r => if j.val < i'.val then pairCongruenceMod (f j) (f i') S else 1)
        (Finset.mem_univ i)
      simpa [hlt] using hm
    have h2 : (∏ i' : Fin r, if j.val < i'.val then pairCongruenceMod (f j) (f i') S else 1) ∣
        congruenceModulus f S :=
      Finset.dvd_prod_of_mem
        (fun j' : Fin r => ∏ i' : Fin r,
          if j'.val < i'.val then pairCongruenceMod (f j') (f i') S else 1)
        (Finset.mem_univ j)
    exact Nat.dvd_trans h1 h2

private lemma congruenceModulus_criterion {r : ℕ}
    (f : Fin r → QSeries ℤ) (S : List ℕ) (p : ℕ)
    (hp : Nat.Prime p) (hSpos : ∀ n ∈ S, 1 ≤ n) (hndvd : ¬ p ∣ congruenceModulus f S)
    (F : Type) [Field F] (T : ℕ → QSeries F → QSeries F)
    (hpF : (p : F) = 0)
    (hT : ∀ n, 1 ≤ n → IsLinearOp (T n))
    (heig : ∀ i, IsNormalizedEigenform T (redQSeries (F := F) (f i))
      (redQSeries (F := F) (f i))) :
    LinIndepQSeries (F := F) (fun i => redQSeries (F := F) (f i)) := by
  refine eigenforms_linIndep T (fun i => redQSeries (F := F) (f i))
    (fun i => redQSeries (F := F) (f i)) hT heig ?_
  intro i j hij
  have hnot_pair : ¬ p ∣ pairCongruenceMod (f i) (f j) S :=
    fun h => hndvd (Nat.dvd_trans h (pairCongruenceMod_dvd_congruenceModulus f S hij))
  have hnot_all : ¬ ∀ n ∈ S, p ∣ (f i n - f j n).natAbs :=
    fun h => hnot_pair ((dvd_pairCongruenceMod_iff (f i) (f j) S p).mpr h)
  classical
  have hex : ∃ n ∈ S, ¬ p ∣ (f i n - f j n).natAbs := by
    by_contra hno
    exact hnot_all fun n hn => by
      by_contra hnd
      exact hno ⟨n, hn, hnd⟩
  rcases hex with ⟨n, hnS, hnd⟩
  refine ⟨n, hSpos n hnS, ?_⟩
  intro heq
  have hsub0 : ((f i n - f j n : ℤ) : F) = 0 := by
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr heq
  have hdvd_int : (p : ℤ) ∣ (f i n - f j n) := int_cast_eq_zero_imp_dvd hp hpF hsub0
  exact hnd (nat_dvd_natAbs_iff.mpr hdvd_int)

/-! ### Section 5: Explicit Level N = 11 Computation and Non-Eigenform Counterexample -/

private lemma level11_diff_at_2 : sigma1NoDiv 11 2 - f11Coeff 2 = 5 := by
  decide

private lemma level11_sep_primes (p : ℕ) (hp : Nat.Prime p) (hp5 : p ≠ 5)
    (F : Type) [Field F] (hpF : (p : F) = 0) :
    (sigma1NoDiv 11 2 : F) ≠ (f11Coeff 2 : F) := by
  intro heq
  have hsub0 : ((sigma1NoDiv 11 2 - f11Coeff 2 : ℤ) : F) = 0 := by
    rw [Int.cast_sub]
    exact sub_eq_zero.mpr heq
  rw [level11_diff_at_2] at hsub0
  have hdvd : (p : ℤ) ∣ (5 : ℤ) := int_cast_eq_zero_imp_dvd hp hpF hsub0
  have hdvd_nat : p ∣ 5 := Int.natCast_dvd_natCast.mp hdvd
  rcases (by decide : Nat.Prime 5).eq_one_or_self_of_dvd p hdvd_nat with h1 | h5
  · exact hp.ne_one h1
  · exact hp5 h5

private lemma level11_congruence_mod_5 :
    5 ∣ (11 - 1 : ℤ) ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 6 → (5 : ℤ) ∣ (sigma1NoDiv 11 n - f11Coeff n) := by
  refine ⟨by decide, ?_⟩
  intro n h1 h6
  have h1' : (5 : ℤ) ∣ (sigma1NoDiv 11 1 - f11Coeff 1) := by decide
  have h2' : (5 : ℤ) ∣ (sigma1NoDiv 11 2 - f11Coeff 2) := by decide
  have h3' : (5 : ℤ) ∣ (sigma1NoDiv 11 3 - f11Coeff 3) := by decide
  have h4' : (5 : ℤ) ∣ (sigma1NoDiv 11 4 - f11Coeff 4) := by decide
  have h5' : (5 : ℤ) ∣ (sigma1NoDiv 11 5 - f11Coeff 5) := by decide
  have h6' : (5 : ℤ) ∣ (sigma1NoDiv 11 6 - f11Coeff 6) := by decide
  match n with
  | 1 => exact h1'
  | 2 => exact h2'
  | 3 => exact h3'
  | 4 => exact h4'
  | 5 => exact h5'
  | 6 => exact h6'
  | 0 => omega
  | n + 7 => omega

private lemma non_eigenform_counterexample (p : ℕ) (hp : Nat.Prime p) (hp5 : 5 ≤ p)
    (F : Type) [Field F] (hpF : (p : F) = 0) :
    ∃ f : Fin 3 → QSeries F,
      (∀ i, f i 0 = 0 ∧ f i 1 = 1) ∧
      (∀ i j, i ≠ j → ∃ n, 1 ≤ n ∧ f i n ≠ f j n) ∧
      ¬ LinIndepQSeries f := by
  let f : Fin 3 → QSeries F := fun i k =>
    if k = 1 then 1 else if k = 2 then ((i.val + 1 : ℕ) : F) else 0
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i
    exact ⟨rfl, rfl⟩
  · intro i j hij
    refine ⟨2, by omega, ?_⟩
    intro heq
    have heq' : ((i.val + 1 : ℕ) : F) = ((j.val + 1 : ℕ) : F) := by
      simpa [f] using heq
    have hsub0 : ((((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ) : ℤ) : F) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
      exact sub_eq_zero.mpr heq'
    have hdvd : (p : ℤ) ∣ (((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)) :=
      int_cast_eq_zero_imp_dvd hp hpF hsub0
    have hdvd_nat : p ∣ (((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)).natAbs :=
      nat_dvd_natAbs_iff.mpr hdvd
    have hpos : 0 < (((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)).natAbs := by
      have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
      omega
    have hle : (((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)).natAbs ≤ 2 := by
      have hi := i.isLt
      have hj := j.isLt
      omega
    have hple : p ≤ (((i.val + 1 : ℕ) : ℤ) - ((j.val + 1 : ℕ) : ℤ)).natAbs :=
      Nat.le_of_dvd hpos hdvd_nat
    omega
  · intro hli
    have hsum3 : ∀ (g : Fin 3 → F), ∑ i : Fin 3, g i = g 0 + g 1 + g 2 := by
      intro g
      have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
      rw [huniv]
      simp [Finset.sum_insert, Finset.sum_singleton, add_assoc]
    let c : Fin 3 → F := fun i => if i = 0 then 1 else if i = 1 then -(1 + 1) else 1
    have hsum : ∀ k, ∑ i : Fin 3, c i * f i k = 0 := by
      intro k
      rw [hsum3]
      by_cases hk1 : k = 1
      · subst hk1
        simp [c, f, neg_add_rev]
      · by_cases hk2 : k = 2
        · subst hk2
          have h10 : (1 : Fin 3) ≠ 0 := by decide
          have h20 : (2 : Fin 3) ≠ 0 := by decide
          have h21 : (2 : Fin 3) ≠ 1 := by decide
          simp only [c, f, hk1, h10, h20, h21, ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two,
            one_mul, Nat.cast_add, Nat.cast_one, Nat.cast_zero, zero_add]
          have h2 : ((2 : ℕ) : F) = 1 + 1 := by
            have : (2 : ℕ) = 1 + 1 := rfl
            rw [this, Nat.cast_add, Nat.cast_one]
          rw [h2, neg_mul, mul_add, add_mul, one_mul, neg_add, neg_add]
          rw [add_assoc, add_assoc, add_assoc]
          have hc1 : (-1 : F) + (-1 + (-1 + (1 + (1 + 1)))) = 0 := by
            rw [← add_assoc (-1 : F) 1, neg_add_cancel, zero_add]
            rw [← add_assoc (-1 : F) 1, neg_add_cancel, zero_add]
            exact neg_add_cancel 1
          rw [← add_assoc (1 : F) (-1), add_neg_cancel, zero_add, add_assoc (-1 : F),
            add_assoc (1 : F)]
          exact hc1
        · simp [c, f, hk1, hk2]
    have hc0 : c 0 = 0 := hli c hsum 0
    simp [c] at hc0

end OMA.P_mo_444881

open OMA.S_mo_444881 OMA.P_mo_444881

theorem OMA.solution : type_of% @OMA.S_mo_444881.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r F _ T f lam hT heig hsep
    exact eigenforms_linIndep T f lam hT heig hsep
  · intro r F _ T f hT hcusp
    exact cusp_eigenforms_dichotomy T f hT hcusp
  · intro F _ E f hf0 hf1 heq
    exact eisenstein_cusp_dichotomy E f hf0 hf1 heq
  · intro r f S p hp hSpos hndvd F _ T hpF hT heig
    exact congruenceModulus_criterion f S p hp hSpos hndvd F T hpF hT heig
  · exact ⟨level11_diff_at_2, level11_sep_primes, level11_congruence_mod_5,
      non_eigenform_counterexample⟩
