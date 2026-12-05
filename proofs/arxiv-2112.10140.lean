import OMAStatements.S_arxiv_2112_10140
import Mathlib

theorem OMA.aux_window {M : Type*} [CommMonoid M] (f : ℕ → M) (p : ℕ) (hp : 0 < p)
    (hf : ∀ n, f (n + p) = f n) (n : ℕ) :
    ∏ i ∈ Finset.range p, f (n + i) = ∏ i ∈ Finset.range p, f i := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← ih, Finset.prod_range_succ, Finset.prod_range_succ']
    have h1 : f (n + 1 + q) = f (n + 0) := by
      rw [add_zero, ← hf n]
      congr 1
      omega
    rw [h1]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    congr 1
    omega

open OMA.S_arxiv_2112_10140 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_10140.main := by
  intro k V _ _ _ p _ hp A α hnil b hb v
  obtain ⟨N, hN⟩ := hb
  obtain ⟨m, hm⟩ := hnil
  obtain ⟨a, ha0, hrec⟩ : ∃ a : ℕ → V, a 0 = v ∧ ∀ n, a (n + 1) = step A α n (a n) + b n :=
    ⟨fun n => Nat.rec v (fun n x => step A α n x + b n) n, rfl, fun n => rfl⟩
  refine ⟨a, ⟨?_, ha0, hrec⟩, ?_⟩
  · obtain ⟨f, hf⟩ : ∃ f : ℕ → Polynomial k,
        ∀ n, f n = Polynomial.C ((n : k) * α) - Polynomial.X := ⟨_, fun n => rfl⟩
    have hfstep : ∀ n, Polynomial.aeval A (f n) = step A α n := by
      intro n
      rw [hf, map_sub, Polynomial.aeval_C, Polynomial.aeval_X, Module.algebraMap_end_eq_smul_id]
      rfl
    have hfper : ∀ n, f (n + p) = f n := by
      intro n
      rw [hf, hf, Nat.cast_add, CharP.cast_eq_zero k p, add_zero]
    have hW : ∀ n, ∏ i ∈ Finset.range p, f (n + i) = ∏ i ∈ Finset.range p, f i :=
      OMA.aux_window f p hp hfper
    have hP : ∀ j, Polynomial.aeval A (∏ i ∈ Finset.range j, f i) = transition A α j := by
      intro j
      induction j with
      | zero => simp [transition]
      | succ j ih =>
        rw [Finset.prod_range_succ, mul_comm, map_mul, ih, hfstep]
        rfl
    have htail : ∀ M, N ≤ M → ∀ j,
        a (M + j) = Polynomial.aeval A (∏ i ∈ Finset.range j, f (M + i)) (a M) := by
      intro M hM j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Finset.prod_range_succ, mul_comm, map_mul, hfstep, ← add_assoc, hrec,
          hN (M + j) (le_trans hM (Nat.le_add_right _ _)), add_zero, ih]
        rfl
    have hper : ∀ M, N ≤ M → a (M + p) = transition A α p (a M) := by
      intro M hM
      rw [htail M hM p, hW, hP]
    have hpow : ∀ q, a (N + q * p) = ((transition A α p) ^ q) (a N) := by
      intro q
      induction q with
      | zero => simp
      | succ q ih =>
        rw [add_one_mul, ← add_assoc, hper (N + q * p) (Nat.le_add_right _ _), ih, pow_succ']
        rfl
    have hzero : a (N + m * p) = 0 := by
      simp [hpow, hm]
    refine ⟨N + m * p, ?_⟩
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact hzero
    | succ n hn ih =>
      rw [hrec, ih, map_zero, hN n (le_trans (Nat.le_add_right _ _) hn), add_zero]
  · rintro a' ⟨-, ha'0, hrec'⟩
    funext n
    induction n with
    | zero => rw [ha'0, ha0]
    | succ n ih => rw [hrec', hrec, ih]
