import OMAStatements.S_mo_51222
import Mathlib

-- Problem: mo-51222
-- Upstream: https://mathoverflow.net/questions/51222
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_51222

open OMA.S_mo_51222

private theorem degrees {r : ℕ} (deg : Fin r → ℕ)
    (odd : ∀ i, deg i % 2 = 1) :
    (∀ S : Finset (Fin r), hdeg deg S = 0 ↔ S = ∅) ∧
    (∀ S : Finset (Fin r), hdeg deg S = 1 ↔ ∃ i : Fin r, S = {i} ∧ deg i = 1) ∧
    (∀ S : Finset (Fin r), hdeg deg S = 2 ↔
      ∃ i j : Fin r, i ≠ j ∧ S = {i, j} ∧ deg i = 1 ∧ deg j = 1) := by
  have split (S : Finset (Fin r)) (i : Fin r) (hi : i ∈ S) :
      hdeg deg (S.erase i) + deg i = hdeg deg S :=
    Finset.sum_erase_add S deg hi
  have zero (S : Finset (Fin r)) : hdeg deg S = 0 ↔ S = ∅ := by
    constructor
    · intro h
      by_contra hn
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      have hs := split S i hi
      have ho := odd i
      omega
    · rintro rfl
      simp [hdeg]
  have one (S : Finset (Fin r)) : hdeg deg S = 1 ↔
      ∃ i : Fin r, S = {i} ∧ deg i = 1 := by
    constructor
    · intro h
      have hn : S ≠ ∅ := by
        rintro rfl
        simp [hdeg] at h
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
      have hs := split S i hi
      have ho := odd i
      have he := (zero (S.erase i)).mp (by omega)
      refine ⟨i, ?_, by omega⟩
      rw [← Finset.insert_erase hi, he]
      rfl
    · rintro ⟨i, rfl, hi⟩
      simpa [hdeg] using hi
  refine ⟨zero, one, fun S => ?_⟩
  constructor
  · intro h
    have hn : S ≠ ∅ := by
      rintro rfl
      simp [hdeg] at h
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hn
    have hs := split S i hi
    have ho := odd i
    obtain ⟨j, hj, hd⟩ := (one (S.erase i)).mp (by omega)
    have hji : j ∈ S.erase i := by simp [hj]
    refine ⟨i, j, (Finset.ne_of_mem_erase hji).symm, ?_, by omega, hd⟩
    rw [← Finset.insert_erase hi, hj]
  · rintro ⟨i, j, hij, rfl, hi, hj⟩
    simp [hdeg, hij, hi, hj]

private theorem prefix_succ {B : Type*} {n m : ℕ} (f : Fin n → B) (hm : m < n) :
    prefixTuple f (show m + 1 ≤ n from hm) =
      Fin.snoc (prefixTuple f (Nat.le_of_lt hm)) (f ⟨m, hm⟩) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [Fin.snoc_last]
    rfl
  · rw [Fin.snoc_castSucc]
    rfl

variable {B : Type*} [CommRing B]

private theorem regular_implies {n : ℕ} (f : Fin n → B) (hf : IsRegularSeq f) :
    KoszulH1Zero f := by
  induction n with
  | zero =>
    intro c _
    exact ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0⟩, fun i => i.elim0⟩
  | succ n ih =>
    let p : Fin n → B := fun i => f i.castSucc
    let g : B := f (Fin.last n)
    have hp : IsRegularSeq p := by
      intro k a ha
      exact hf k.castSucc a ha
    intro c hc
    change ∑ i, c i * f i = 0 at hc
    rw [Fin.sum_univ_castSucc] at hc
    have hlast : InPrefixIdeal f (Fin.last n) (c (Fin.last n) * g) := by
      refine ⟨fun i => -c i.castSucc, ?_⟩
      change c (Fin.last n) * g = ∑ i : Fin n, -c i.castSucc * f i.castSucc
      simp only [neg_mul, Finset.sum_neg_distrib]
      change (∑ i : Fin n, c i.castSucc * f i.castSucc) + c (Fin.last n) * g = 0 at hc
      linear_combination hc
    obtain ⟨b, hb⟩ := hf (Fin.last n) (c (Fin.last n)) hlast
    change c (Fin.last n) = ∑ i : Fin n, b i * p i at hb
    let d : Fin n → B := fun i => c i.castSucc + b i * g
    have hd : IsKoszulCycle p d := by
      change (∑ i : Fin n, (c i.castSucc + b i * g) * p i) = 0
      simp only [add_mul, Finset.sum_add_distrib, show
        (∀ i : Fin n, b i * g * p i = (b i * p i) * g) from fun i => mul_right_comm ..,
        ← Finset.sum_mul, ← hb]
      exact hc
    obtain ⟨A, ⟨hdiag, hskew⟩, hA⟩ := ih p hp d hd
    let M : Fin (n + 1) → Fin (n + 1) → B :=
      Fin.snoc (fun i => Fin.snoc (A i) (-b i)) (Fin.snoc b 0)
    refine ⟨M, ⟨?_, ?_⟩, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [M]
      · simp [M, hdiag]
    · intro i j
      refine Fin.lastCases ?_ (fun k => ?_) i
      · refine Fin.lastCases ?_ (fun l => ?_) j <;> simp [M]
      · refine Fin.lastCases ?_ (fun l => ?_) j <;> simp [M, hskew k]
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa [M, p, Fin.sum_univ_castSucc] using hb
      · have hj := hA j
        change c j.castSucc + b j * g = ∑ k : Fin n, A j k * p k at hj
        simp only [M, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, neg_mul]
        change c j.castSucc = (∑ k : Fin n, A j k * p k) + -(b j * g)
        linear_combination hj

private theorem descend {n : ℕ} (f : Fin n → B) (g : B)
    (hz : KoszulH1Zero (Fin.snoc f g)) :
    (∀ a : B, (∃ b : Fin n → B, a * g = ∑ i : Fin n, b i * f i) →
      ∃ b : Fin n → B, a = ∑ i : Fin n, b i * f i) ∧
    (∀ c : Fin n → B, IsKoszulCycle f c →
      ∃ c' : Fin n → B, IsKoszulCycle f c' ∧
        IsKoszulBdry f (fun i => c i - g * c' i)) := by
  have cycle_snoc (c : Fin n → B) (a : B) :
      IsKoszulCycle (Fin.snoc f g) (Fin.snoc c a) ↔
        (∑ i : Fin n, c i * f i) + a * g = 0 := by
    simp only [IsKoszulCycle, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  constructor
  · rintro a ⟨b, hb⟩
    have hc := (cycle_snoc (fun i => -b i) a).mpr (by
      simp only [neg_mul, Finset.sum_neg_distrib, ← hb, neg_add_cancel])
    obtain ⟨A, ⟨hdiag, _⟩, hA⟩ := hz _ hc
    refine ⟨fun i => A (Fin.last n) i.castSucc, ?_⟩
    simpa only [Fin.snoc_last, Fin.sum_univ_castSucc, Fin.snoc_castSucc, hdiag, zero_mul,
      add_zero] using hA (Fin.last n)
  · intro c hc
    have hce := (cycle_snoc c 0).mpr (by simpa only [zero_mul, add_zero, IsKoszulCycle] using hc)
    obtain ⟨A, ⟨hdiag, hskew⟩, hA⟩ := hz _ hce
    refine ⟨fun i => A i.castSucc (Fin.last n), ?_, ?_⟩
    · have hlast := hA (Fin.last n)
      simp only [Fin.snoc_last, Fin.sum_univ_castSucc, Fin.snoc_castSucc, hdiag,
        zero_mul, add_zero] at hlast
      change ∑ i : Fin n, A i.castSucc (Fin.last n) * f i = 0
      simp only [hskew _ (Fin.last n), neg_mul, Finset.sum_neg_distrib, ← hlast, neg_zero]
    · refine ⟨fun i j => A i.castSucc j.castSucc, ⟨fun i => hdiag _, fun i j => hskew _ _⟩, ?_⟩
      intro i
      have hi := hA i.castSucc
      simp only [Fin.snoc_castSucc, Fin.sum_univ_castSucc, Fin.snoc_last] at hi
      linear_combination hi

private theorem converse {n : ℕ} (f : Fin n → B)
    (hn : PrefixH1Nakayama f) (hz : KoszulH1Zero f) : IsRegularSeq f := by
  have allPrefixes (m : ℕ) (hm : m ≤ n) : KoszulH1Zero (prefixTuple f hm) := by
    refine Nat.decreasingInduction (motive := fun m hm => KoszulH1Zero (prefixTuple f hm))
      ?_ ?_ hm
    · intro k hk h
      rw [prefix_succ f hk] at h
      exact hn k hk (descend _ _ h).2
    · exact hz
  intro k a ha
  have h := allPrefixes (k.val + 1) k.isLt
  rw [prefix_succ f k.isLt] at h
  exact (descend _ _ h).1 a ha

end OMA.Aux_mo_51222

theorem OMA.solution : type_of% @OMA.S_mo_51222.main := by
  open OMA.S_mo_51222 OMA.Aux_mo_51222 in
  refine ⟨fun deg h => degrees deg h, ?_, fun f h => regular_implies f h,
    fun f g h => descend f g h, fun f h => ⟨converse f h, regular_implies f⟩⟩
  intro r deg S
  exact ⟨Finset.sum_add_sum_compl S deg, compl_compl S⟩
