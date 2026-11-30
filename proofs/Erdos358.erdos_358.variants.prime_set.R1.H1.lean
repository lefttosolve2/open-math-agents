import OMAReductions.R_Erdos358_erdos_358_variants_prime_set_R1

-- Step Erdos358.erdos_358.variants.prime_set.R1.H1: hypothesis H1 of reduction Erdos358.erdos_358.variants.prime_set.R1
-- Credit: @shenxicao
import Mathlib

open Filter

theorem OMA.A_ge (i : ℕ) : i ≤ Nat.nth Nat.Prime i :=
  (Nat.nth_strictMono Nat.infinite_setOf_prime).id_le i

theorem OMA.A_pos (i : ℕ) : 0 < Nat.nth Nat.Prime i :=
  (Nat.prime_nth_prime i).pos

theorem OMA.reps_finite (n : ℕ) (hn : 1 ≤ n) :
    (Erdos358.intervalRepresentations (Nat.nth Nat.Prime) n).Finite := by
  apply (Set.finite_Icc (1, 1) (n, n)).subset
  rintro ⟨u, v⟩ ⟨hu, hv, hsum⟩
  have huv : u ≤ v := by
    by_contra h
    push_neg at h
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty] at hsum
    omega
  have hvle : Nat.nth Nat.Prime v ≤ n := by
    rw [hsum]
    exact Finset.single_le_sum (fun i _ => Nat.zero_le _) (Finset.mem_Icc.mpr ⟨huv, le_rfl⟩)
  have := OMA.A_ge v
  simp only [Set.mem_Icc, Prod.mk_le_mk]
  omega

theorem OMA.f_ge (k n : ℕ) (hn : 1 ≤ n) (s : Finset ℕ) (hs : s.card = k)
    (hb : ∀ a ∈ s, ∃ b : ℕ, (∑ i ∈ Finset.Icc 1 a, Nat.nth Nat.Prime i) + n =
      ∑ i ∈ Finset.Icc 1 b, Nat.nth Nat.Prime i) :
    k ≤ Erdos358.f (Nat.nth Nat.Prime) n := by
  classical
  choose! g hg using hb
  let T : Finset (ℕ × ℕ) := s.image (fun a => (a + 1, g a))
  have hinj : Set.InjOn (fun a => (a + 1, g a)) s := by
    intro x _ y _ hxy
    simp only [Prod.mk.injEq] at hxy
    omega
  have hTcard : T.card = k := by rw [Finset.card_image_of_injOn hinj, hs]
  have hsub : (T : Set (ℕ × ℕ)) ⊆ Erdos358.intervalRepresentations (Nat.nth Nat.Prime) n := by
    intro p hp
    simp only [T, Finset.coe_image, Set.mem_image, Finset.mem_coe] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    have hab := hg a ha
    have hle : a ≤ g a := by
      by_contra h
      push_neg at h
      have : (∑ i ∈ Finset.Icc 1 (g a), Nat.nth Nat.Prime i) ≤
          ∑ i ∈ Finset.Icc 1 a, Nat.nth Nat.Prime i :=
        Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc le_rfl h.le)
      omega
    have hlt : a < g a := by
      rcases hle.lt_or_eq with h | h
      · exact h
      · rw [← h] at hab; omega
    refine ⟨by omega, by omega, ?_⟩
    have e1 : Finset.Icc 1 (g a) = Finset.Ioc 0 (g a) := rfl
    have e2 : Finset.Icc 1 a = Finset.Ioc 0 a := rfl
    have e3 : Finset.Icc (a + 1) (g a) = Finset.Ioc a (g a) := by ext x; simp only [Finset.mem_Icc, Finset.mem_Ioc]; omega
    show n = ∑ i ∈ Finset.Icc (a + 1) (g a), Nat.nth Nat.Prime i
    rw [e1, e2] at hab
    rw [e3]
    rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le a) hlt.le] at hab
    omega
  rw [Erdos358.f, Nat.card_coe_set_eq, ← hTcard, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard hsub (OMA.reps_finite n hn)

theorem OMA.solution : OMA.R_Erdos358_erdos_358_variants_prime_set_R1.H1 := by
  intro H
  rw [Filter.limsup_eq_iInf_iSup_of_nat]
  refine iInf_eq_top.mpr (fun N => ?_)
  refine iSup₂_eq_top _ |>.mpr ?_
  intro b hb
  obtain ⟨m, rfl⟩ := ENat.ne_top_iff_exists.mp hb.ne
  set K := m + 1 + ∑ j ∈ Finset.range N, Erdos358.f (Nat.nth Nat.Prime) j
  obtain ⟨n, hn, s, hs, hb'⟩ := H K
  have hfn := OMA.f_ge K n hn s hs hb'
  have hnN : N ≤ n := by
    by_contra h
    push_neg at h
    have : Erdos358.f (Nat.nth Nat.Prime) n ≤ ∑ j ∈ Finset.range N, Erdos358.f (Nat.nth Nat.Prime) j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr h)
    omega
  refine ⟨n, hnN, ?_⟩
  exact_mod_cast (show m < Erdos358.f (Nat.nth Nat.Prime) n by omega)
