import OMAStatements.S_mo_69772
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

namespace OMA.P_mo_69772

open OMA.S_mo_69772

/-! ### Section 1: Type A_{N-1} versal deformation and defining representation -/

private lemma W_A_weyl {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K)
    (σ : Equiv.Perm (Fin N)) (x₁ x₂ x₃ : K) :
    W_A (a ∘ σ) x₁ x₂ x₃ = W_A a x₁ x₂ x₃ := by
  unfold W_A
  congr 2
  exact Fintype.prod_equiv σ (fun i => x₁ - a (σ i)) (fun i => x₁ - a i) (fun _ => rfl)

private lemma W_A_zero {K : Type} [CommRing K] {N : ℕ} (x₁ x₂ x₃ : K) :
    W_A (fun _ : Fin N => (0 : K)) x₁ x₂ x₃ = x₁ ^ N + x₂ ^ 2 + x₃ ^ 2 := by
  simp [W_A]

private lemma dW_A_dx₁_at_root {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) (i : Fin N) :
    dW_A_dx₁ a (a i) = (Finset.univ.erase i).prod (fun j => a i - a j) := by
  unfold dW_A_dx₁
  rw [Finset.sum_eq_single i]
  · intro k _ hki
    apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩)
    exact sub_self (a i)
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma isSingular_A_iff {K : Type} [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0)
    {N : ℕ} (a : Fin N → K) :
    IsSingular_A a ↔ ∃ i j : Fin N, i ≠ j ∧ a i = a j := by
  constructor
  · rintro ⟨x₁, x₂, x₃, hW, hd, hx2, hx3⟩
    have h20 : x₂ = 0 := (mul_eq_zero.mp hx2).resolve_left h2
    have h30 : x₃ = 0 := (mul_eq_zero.mp hx3).resolve_left h2
    rw [W_A, h20, h30] at hW
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hW
    rcases Finset.prod_eq_zero_iff.mp hW with ⟨i, _, hi⟩
    have hx1 : x₁ = a i := sub_eq_zero.mp hi
    rw [hx1, dW_A_dx₁_at_root] at hd
    rcases Finset.prod_eq_zero_iff.mp hd with ⟨j, hj, hji⟩
    exact ⟨i, j, (Finset.mem_erase.mp hj).1.symm, sub_eq_zero.mp hji⟩
  · rintro ⟨i, j, hij, haij⟩
    refine ⟨a i, 0, 0, ?_, ?_, by ring, by ring⟩
    · unfold W_A
      have hp : Finset.univ.prod (fun k => a i - a k) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (sub_self (a i))
      rw [hp]; ring
    · rw [dW_A_dx₁_at_root]
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
      rw [haij, sub_self]

private lemma isSingular_F_A_fund_iff {K : Type} [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0)
    {N : ℕ} (a : Fin N → K) (m : K) :
    IsSingular_F_A_fund a m ↔ ∃ i : Fin N, a i = m := by
  constructor
  · rintro ⟨x₁, x₂, x₃, t, hF, _, hx2, hx3, hX⟩
    have h20 : x₂ = 0 := (mul_eq_zero.mp hx2).resolve_left h2
    have h30 : x₃ = 0 := (mul_eq_zero.mp hx3).resolve_left h2
    have hx1 : x₁ = m := sub_eq_zero.mp hX
    rw [F_A_fund, W_A, hX, hx1, h20, h30] at hF
    simp only [mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hF
    rcases Finset.prod_eq_zero_iff.mp hF with ⟨i, _, hi⟩
    exact ⟨i, (sub_eq_zero.mp hi).symm⟩
  · rintro ⟨i, hai⟩
    refine ⟨m, 0, 0, -dW_A_dx₁ a m, ?_, by ring, by ring, by ring, sub_self m⟩
    unfold F_A_fund W_A X_A_fund
    have hp : Finset.univ.prod (fun k => m - a k) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hai, sub_self])
    rw [hp]; ring

/-! ### Section 2: Polynomial identities for Q_D and dQ_D_dz -/

private lemma filter_not_mem_eq_sdiff {N : ℕ} (s : Finset (Fin N)) :
    Finset.univ.filter (fun i => i ∉ s) = Finset.univ \ s := by
  ext i
  simp

private lemma Q_D_weyl {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K)
    (σ : Equiv.Perm (Fin N)) (ε : Fin N → K) (hε : ∀ i : Fin N, ε i ^ 2 = 1) (z : K) :
    Q_D (fun i => ε i * a (σ i)) z = Q_D a z := by
  unfold Q_D
  have hsq : ∀ i : Fin N, (ε i * a (σ i)) ^ 2 = a (σ i) ^ 2 := by
    intro i; rw [mul_pow, hε i, one_mul]
  simp_rw [hsq]
  refine Finset.sum_nbij (fun s => s.map σ.toEmbedding) ?_ ?_ ?_ ?_
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and] at hs ⊢
    exact hs.map
  · intro s₁ _ s₂ _ hEq
    dsimp only at hEq
    ext i
    have h1 : σ i ∈ s₁.map σ.toEmbedding ↔ σ i ∈ s₂.map σ.toEmbedding := by rw [hEq]
    simpa using h1
  · intro t ht
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and] at ht
    refine ⟨t.map σ.symm.toEmbedding, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and]
      exact ht.map
    · ext i
      simp only [Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨j, ⟨k, hk, rfl⟩, rfl⟩
        simpa using hk
      · intro hi
        exact ⟨σ.symm i, ⟨i, hi, rfl⟩, by simp⟩
  · intro s _
    rw [Finset.card_map]
    congr 1
    refine Finset.prod_nbij (fun i => σ i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      intro hmem
      rcases Finset.mem_map.mp hmem with ⟨j, hj, hji⟩
      exact hi (σ.injective hji ▸ hj)
    · intro i₁ _ i₂ _ hEq
      exact σ.injective hEq
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨σ.symm j, ?_, by simp⟩
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      intro hmem
      exact hj (Finset.mem_map.mpr ⟨σ.symm j, hmem, by simp⟩)
    · intro _ _; rfl

private lemma W_D_weyl {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K)
    (σ : Equiv.Perm (Fin N)) (ε : Fin N → K)
    (hε : ∀ i : Fin N, ε i ^ 2 = 1) (hprod : Finset.univ.prod ε = 1)
    (x y z : K) :
    W_D (fun i => ε i * a (σ i)) x y z = W_D a x y z := by
  unfold W_D
  rw [Q_D_weyl a σ ε hε z, Finset.prod_mul_distrib, hprod, one_mul]
  congr 2
  exact Fintype.prod_equiv σ (fun i => a (σ i)) a (fun _ => rfl)

private lemma Q_D_zero_param {K : Type} [CommRing K] {N : ℕ} (hN : 1 ≤ N) (z : K) :
    Q_D (fun _ : Fin N => (0 : K)) z = z ^ (N - 1) := by
  unfold Q_D
  have huniv_mem : Finset.univ ∈
      Finset.univ.powerset.filter (fun s : Finset (Fin N) => s.Nonempty) := by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  rw [Finset.sum_eq_single (Finset.univ : Finset (Fin N))]
  · have hemp : Finset.univ.filter (fun i : Fin N => i ∉ (Finset.univ : Finset (Fin N))) = ∅ := by
      ext i; simp
    rw [hemp, Finset.prod_empty, mul_one, Finset.card_univ, Fintype.card_fin]
  · intro s _ hne
    have hex : ∃ i : Fin N, i ∉ s := by
      by_contra hall
      push Not at hall
      apply hne
      ext i
      simp [hall i]
    rcases hex with ⟨i, hi⟩
    have hprod0 : (Finset.univ.filter (fun j => j ∉ s)).prod (fun _ => (0 : K) ^ 2) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
      norm_num
    rw [hprod0, mul_zero]
  · intro h; exact absurd huniv_mem h

private lemma W_D_zero_param {K : Type} [CommRing K] {N : ℕ} (hN : 1 ≤ N) (x y z : K) :
    W_D (fun _ : Fin N => (0 : K)) x y z = x ^ 2 + y ^ 2 * z - z ^ (N - 1) := by
  unfold W_D
  rw [Q_D_zero_param hN z]
  have hp0 : Finset.univ.prod (fun _ : Fin N => (0 : K)) = 0 :=
    Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) rfl
  rw [hp0]; ring

private lemma z_mul_Q_D_add_prod_sq {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) (z : K) :
    z * Q_D a z + (Finset.univ.prod a) ^ 2 = Finset.univ.prod (fun i => z + a i ^ 2) := by
  rw [Finset.prod_add]
  have hsplit : Finset.univ.powerset =
      insert (∅ : Finset (Fin N))
        (Finset.univ.powerset.filter (fun s : Finset (Fin N) => s.Nonempty)) := by
    ext s
    simp only [Finset.mem_powerset, Finset.subset_univ, Finset.mem_insert, Finset.mem_filter,
      true_and, true_iff]
    by_cases h : s = ∅
    · left; exact h
    · right; exact Finset.nonempty_iff_ne_empty.mpr h
  have hnotmem : (∅ : Finset (Fin N)) ∉
      Finset.univ.powerset.filter (fun s : Finset (Fin N) => s.Nonempty) := by
    simp
  rw [hsplit, Finset.sum_insert hnotmem]
  have hempty : (Finset.prod (∅ : Finset (Fin N)) (fun _ => z)) *
      (Finset.prod (Finset.univ \ ∅) (fun i => a i ^ 2)) = (Finset.univ.prod a) ^ 2 := by
    simp only [Finset.prod_empty, one_mul, Finset.sdiff_empty, Finset.prod_pow]
  rw [hempty, add_comm]
  congr 1
  unfold Q_D
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  have hne : s.Nonempty := (Finset.mem_filter.mp hs).2
  have hpos : 1 ≤ s.card := Finset.Nonempty.card_pos hne
  rw [filter_not_mem_eq_sdiff, Finset.prod_const, ← mul_assoc, ← pow_succ',
    Nat.sub_add_cancel hpos]

private lemma W_D_master_prod_id {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K)
    (x y z : K) :
    -z * W_D a x y z + z * x ^ 2 + (y * z - Finset.univ.prod a) ^ 2 =
      Finset.univ.prod (fun i => z + a i ^ 2) := by
  rw [← z_mul_Q_D_add_prod_sq a z]
  unfold W_D
  ring

private lemma Q_D_add_z_mul_dQ_D {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K) (z : K) :
    Q_D a z + z * dQ_D_dz a z =
      Finset.univ.sum (fun i : Fin N => (Finset.univ.erase i).prod (fun j => z + a j ^ 2)) := by
  have hlhs : Q_D a z + z * dQ_D_dz a z =
      (Finset.univ.powerset.filter (fun s : Finset (Fin N) => s.Nonempty)).sum
        (fun s => (s.card : K) * z ^ (s.card - 1) *
          (Finset.univ \ s).prod (fun i => a i ^ 2)) := by
    unfold Q_D dQ_D_dz
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro s hs
    rw [filter_not_mem_eq_sdiff]
    have hpos : 1 ≤ s.card := Finset.Nonempty.card_pos (Finset.mem_filter.mp hs).2
    by_cases h1 : s.card = 1
    · rw [h1]; simp
    · have h2 : 2 ≤ s.card := by omega
      have hpow : z * z ^ (s.card - 2) = z ^ (s.card - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have hcast : (1 : K) + ((s.card - 1 : ℕ) : K) = (s.card : K) := by
        rw [← Nat.cast_one, ← Nat.cast_add]
        congr 1
        omega
      calc z ^ (s.card - 1) * (Finset.univ \ s).prod (fun i => a i ^ 2) +
            z * (((s.card - 1 : ℕ) : K) * z ^ (s.card - 2) *
              (Finset.univ \ s).prod (fun i => a i ^ 2))
          = (z ^ (s.card - 1) + ((s.card - 1 : ℕ) : K) * (z * z ^ (s.card - 2))) *
              (Finset.univ \ s).prod (fun i => a i ^ 2) := by ring
        _ = ((1 : K) + ((s.card - 1 : ℕ) : K)) * z ^ (s.card - 1) *
              (Finset.univ \ s).prod (fun i => a i ^ 2) := by rw [hpow]; ring
        _ = (s.card : K) * z ^ (s.card - 1) *
              (Finset.univ \ s).prod (fun i => a i ^ 2) := by rw [hcast]
  rw [hlhs]
  have hrhs : Finset.univ.sum (fun i : Fin N => (Finset.univ.erase i).prod (fun j => z + a j ^ 2)) =
      Finset.univ.sum (fun i : Fin N =>
        (Finset.univ.erase i).powerset.sum (fun u =>
          z ^ u.card * ((Finset.univ.erase i) \ u).prod (fun j => a j ^ 2))) := by
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.prod_add]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finset.prod_const]
  rw [hrhs]
  have hdouble :
      (Finset.univ.powerset.filter (fun s : Finset (Fin N) => s.Nonempty)).sum
        (fun s => (s.card : K) * z ^ (s.card - 1) *
          (Finset.univ \ s).prod (fun i => a i ^ 2)) =
      (Finset.univ.powerset.filter (fun s : Finset (Fin N) => s.Nonempty)).sum
        (fun s => s.sum (fun _ =>
          z ^ (s.card - 1) * (Finset.univ \ s).prod (fun j => a j ^ 2))) := by
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_const, nsmul_eq_mul, mul_assoc]
  rw [hdouble]
  symm
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij
    (fun p : (i : Fin N) × Finset (Fin N) =>
      (⟨insert p.1 p.2, p.1⟩ : (s : Finset (Fin N)) × Fin N)) ?_ ?_ ?_ ?_
  · intro ⟨i, u⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and,
      Finset.mem_filter] at hp ⊢
    exact ⟨⟨Finset.subset_univ _, Finset.insert_nonempty i u⟩, Finset.mem_insert_self i u⟩
  · intro ⟨i₁, u₁⟩ hp₁ ⟨i₂, u₂⟩ hp₂ hEq
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset,
      true_and] at hp₁ hp₂
    dsimp only at hEq
    have hi : i₁ = i₂ := congrArg Sigma.snd hEq
    subst hi
    have hs : insert i₁ u₁ = insert i₁ u₂ := congrArg Sigma.fst hEq
    have hu1 : i₁ ∉ u₁ := fun h => (Finset.mem_erase.mp (hp₁ h)).1 rfl
    have hu2 : i₁ ∉ u₂ := fun h => (Finset.mem_erase.mp (hp₂ h)).1 rfl
    have hu : u₁ = u₂ := by
      have h1 := congrArg (fun t => t.erase i₁) hs
      simpa [Finset.erase_insert hu1, Finset.erase_insert hu2] using h1
    subst hu
    rfl
  · intro ⟨s, i⟩ hs
    simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and] at hs
    refine ⟨⟨i, s.erase i⟩, ?_, ?_⟩
    · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and]
      intro j hj
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩
    · dsimp only
      ext
      · simp [Finset.insert_erase hs.2]
      · rfl
  · intro ⟨i, u⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_powerset, true_and] at hp
    have hu : i ∉ u := fun h => (Finset.mem_erase.mp (hp h)).1 rfl
    have hcard : (insert i u).card - 1 = u.card := by
      rw [Finset.card_insert_of_notMem hu]; omega
    have hsdiff : Finset.univ.erase i \ u = Finset.univ \ insert i u := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
        Finset.mem_insert, true_and, not_or]
    rw [hcard, hsdiff]

private lemma W_D_master_deriv_id {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K)
    (x y z : K) :
    W_D a x y z + z * (y ^ 2 - dQ_D_dz a z) - y * (2 * y * z - 2 * Finset.univ.prod a) =
      x ^ 2 - Finset.univ.sum (fun i : Fin N =>
        (Finset.univ.erase i).prod (fun j => z + a j ^ 2)) := by
  rw [← Q_D_add_z_mul_dQ_D a z]
  unfold W_D
  ring

private lemma Q_D_at_zero_of_two_zeros {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K)
    {i j : Fin N} (hij : i ≠ j) (hi : a i = 0) (hj : a j = 0) :
    Q_D a 0 = 0 := by
  unfold Q_D
  apply Finset.sum_eq_zero
  intro s hs
  have hpos : 1 ≤ s.card := Finset.Nonempty.card_pos (Finset.mem_filter.mp hs).2
  by_cases h1 : s.card = 1
  · have hex : i ∉ s ∨ j ∉ s := by
      by_contra hboth
      push Not at hboth
      rcases Finset.card_eq_one.mp h1 with ⟨k, rfl⟩
      have hki : i = k := Finset.mem_singleton.mp hboth.1
      have hkj : j = k := Finset.mem_singleton.mp hboth.2
      exact hij (hki.trans hkj.symm)
    rcases hex with hni | hnj
    · have hp0 : (Finset.univ.filter (fun k => k ∉ s)).prod (fun k => a k ^ 2) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩)
        rw [hi]; norm_num
      rw [hp0, mul_zero]
    · have hp0 : (Finset.univ.filter (fun k => k ∉ s)).prod (fun k => a k ^ 2) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnj⟩)
        rw [hj]; norm_num
      rw [hp0, mul_zero]
  · have hge : s.card - 1 ≠ 0 := by omega
    rw [zero_pow hge, zero_mul]

private lemma dQ_D_at_zero_of_two_zeros {K : Type} [CommRing K] {N : ℕ} (a : Fin N → K)
    {i j : Fin N} (hij : i ≠ j) (hi : a i = 0) (hj : a j = 0) :
    dQ_D_dz a 0 = ((Finset.univ.erase i).erase j).prod (fun k => a k ^ 2) := by
  unfold dQ_D_dz
  have hpair_mem : ({i, j} : Finset (Fin N)) ∈
      Finset.univ.powerset.filter (fun s : Finset (Fin N) => s.Nonempty) := by
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    exact ⟨i, Finset.mem_insert_self i {j}⟩
  rw [Finset.sum_eq_single ({i, j} : Finset (Fin N))]
  · have hcard : ({i, j} : Finset (Fin N)).card = 2 := Finset.card_pair hij
    have hfilt : Finset.univ.filter (fun k => k ∉ ({i, j} : Finset (Fin N))) =
        (Finset.univ.erase i).erase j := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, not_or, Finset.mem_erase, and_true]
      exact and_comm
    rw [hcard, hfilt]
    norm_num
  · intro s hs hne
    have hpos : 1 ≤ s.card := Finset.Nonempty.card_pos (Finset.mem_filter.mp hs).2
    by_cases h1 : s.card = 1
    · rw [h1]; norm_num
    · by_cases h2 : s.card = 2
      · have hex : i ∉ s ∨ j ∉ s := by
          by_contra hboth
          push Not at hboth
          have hsub : ({i, j} : Finset (Fin N)) ⊆ s := by
            intro k hk
            rcases Finset.mem_insert.mp hk with rfl | hk'
            · exact hboth.1
            · rw [Finset.mem_singleton.mp hk']; exact hboth.2
          have hEq : ({i, j} : Finset (Fin N)) = s :=
            Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_pair hij, h2])
          exact hne hEq.symm
        rcases hex with hni | hnj
        · have hp0 : (Finset.univ.filter (fun k => k ∉ s)).prod (fun k => a k ^ 2) = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hni⟩)
            rw [hi]; norm_num
          rw [hp0, mul_zero]
        · have hp0 : (Finset.univ.filter (fun k => k ∉ s)).prod (fun k => a k ^ 2) = 0 := by
            apply Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hnj⟩)
            rw [hj]; norm_num
          rw [hp0, mul_zero]
      · have hge : s.card - 2 ≠ 0 := by omega
        rw [zero_pow hge, mul_zero, zero_mul]
  · intro h; exact absurd hpair_mem h

/-! ### Section 3: Type D_N discriminant and vector representation 2N -/

private lemma isSingular_D_iff {K : Type} [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0)
    {N : ℕ} (a : Fin N → K) :
    IsSingular_D a ↔ ∃ i j : Fin N, i ≠ j ∧ a i ^ 2 = a j ^ 2 := by
  constructor
  · rintro ⟨x, y, z, hW, hx, hy, hz⟩
    have hx0 : x = 0 := (mul_eq_zero.mp hx).resolve_left h2
    have hyz : y * z - Finset.univ.prod a = 0 := by
      have hfac : 2 * (y * z - Finset.univ.prod a) = 0 := by
        calc 2 * (y * z - Finset.univ.prod a) = 2 * y * z - 2 * Finset.univ.prod a := by ring
          _ = 0 := hy
      exact (mul_eq_zero.mp hfac).resolve_left h2
    have hprod0 : Finset.univ.prod (fun i => z + a i ^ 2) = 0 := by
      rw [← W_D_master_prod_id a x y z, hW, hx0, hyz]
      ring
    rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨i, _, hi⟩
    have hzval : z = -(a i ^ 2) := eq_neg_of_add_eq_zero_left hi
    have hsum0 : Finset.univ.sum (fun k : Fin N =>
        (Finset.univ.erase k).prod (fun j => z + a j ^ 2)) = 0 := by
      have hm := W_D_master_deriv_id a x y z
      rw [hW, hz, hy, hx0] at hm
      have h0 : (0 : K) = -(Finset.univ.sum (fun k : Fin N =>
          (Finset.univ.erase k).prod (fun j => z + a j ^ 2))) := by
        simpa using hm
      exact neg_eq_zero.mp h0.symm
    rw [Finset.sum_eq_single i] at hsum0
    · rcases Finset.prod_eq_zero_iff.mp hsum0 with ⟨j, hj, hji⟩
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [hzval] at hji
      exact ⟨i, j, hne, eq_of_sub_eq_zero (by
        calc a i ^ 2 - a j ^ 2 = -(-a i ^ 2 + a j ^ 2) := by ring
          _ = 0 := by rw [hji, neg_zero])⟩
    · intro k _ hki
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hki.symm, Finset.mem_univ i⟩)
      exact hi
    · intro hi'; exact absurd (Finset.mem_univ i) hi'
  · rintro ⟨i, j, hij, hsq⟩
    have hdiff : (a j - a i) * (a j + a i) = 0 := by
      calc (a j - a i) * (a j + a i) = a j ^ 2 - a i ^ 2 := by ring
        _ = 0 := by rw [hsq, sub_self]
    have hprod_split : Finset.univ.prod a =
        a i * a j * ((Finset.univ.erase i).erase j).prod a := by
      have h1 : Finset.univ.prod a = a i * (Finset.univ.erase i).prod a :=
        (Finset.mul_prod_erase Finset.univ a (Finset.mem_univ i)).symm
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
      have h2' : (Finset.univ.erase i).prod a = a j * ((Finset.univ.erase i).erase j).prod a :=
        (Finset.mul_prod_erase (Finset.univ.erase i) a hj_mem).symm
      rw [h1, h2', mul_assoc]
    have hcases : ∃ ε : K, ε ^ 2 = 1 ∧ a j = ε * a i := by
      rcases mul_eq_zero.mp hdiff with h1 | h2'
      · exact ⟨1, by ring, by rw [one_mul]; exact sub_eq_zero.mp h1⟩
      · exact ⟨-1, by ring, by rw [neg_one_mul]; exact eq_neg_of_add_eq_zero_left h2'⟩
    rcases hcases with ⟨ε, hε, haj⟩
    let y₀ : K := -ε * ((Finset.univ.erase i).erase j).prod a
    let z₀ : K := -(a i ^ 2)
    have hyz0 : y₀ * z₀ = Finset.univ.prod a := by
      rw [hprod_split, haj]
      dsimp only [y₀, z₀]
      ring
    have hy0 : 2 * y₀ * z₀ - 2 * Finset.univ.prod a = 0 := by
      calc 2 * y₀ * z₀ - 2 * Finset.univ.prod a = 2 * (y₀ * z₀) - 2 * Finset.univ.prod a := by ring
        _ = 0 := by rw [hyz0, sub_self]
    refine ⟨0, y₀, z₀, ?_, by ring, hy0, ?_⟩
    · by_cases hai : a i = 0
      · have haj0 : a j = 0 := by rw [haj, hai, mul_zero]
        have hz0 : z₀ = 0 := by dsimp only [z₀]; rw [hai]; ring
        have hP0 : Finset.univ.prod a = 0 := by rw [hprod_split, hai]; ring
        unfold W_D
        rw [hz0, hP0, Q_D_at_zero_of_two_zeros a hij hai haj0]
        ring
      · have hz0ne : z₀ ≠ 0 := by
          dsimp only [z₀]
          exact neg_ne_zero.mpr (pow_ne_zero 2 hai)
        have hprod0 : Finset.univ.prod (fun k => z₀ + a k ^ 2) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          dsimp only [z₀]; ring
        have hm := W_D_master_prod_id a 0 y₀ z₀
        rw [hprod0, hyz0] at hm
        have hzw : (-z₀) * W_D a 0 y₀ z₀ = 0 := by
          calc (-z₀) * W_D a 0 y₀ z₀
              = -z₀ * W_D a 0 y₀ z₀ + z₀ * 0 ^ 2 + (Finset.univ.prod a - Finset.univ.prod a) ^ 2 := by
                  ring
            _ = 0 := hm
        exact (mul_eq_zero.mp hzw).resolve_left (neg_ne_zero.mpr hz0ne)
    · by_cases hai : a i = 0
      · have haj0 : a j = 0 := by rw [haj, hai, mul_zero]
        have hz0 : z₀ = 0 := by dsimp only [z₀]; rw [hai]; ring
        rw [hz0, dQ_D_at_zero_of_two_zeros a hij hai haj0]
        dsimp only [y₀]
        rw [mul_pow, neg_sq, hε, one_mul, Finset.prod_pow, sub_self]
      · have hz0ne : z₀ ≠ 0 := by
          dsimp only [z₀]
          exact neg_ne_zero.mpr (pow_ne_zero 2 hai)
        have hprod0 : Finset.univ.prod (fun k => z₀ + a k ^ 2) = 0 := by
          apply Finset.prod_eq_zero (Finset.mem_univ i)
          dsimp only [z₀]; ring
        have hW0 : W_D a 0 y₀ z₀ = 0 := by
          have hm := W_D_master_prod_id a 0 y₀ z₀
          rw [hprod0, hyz0] at hm
          have hzw : (-z₀) * W_D a 0 y₀ z₀ = 0 := by
            calc (-z₀) * W_D a 0 y₀ z₀
                = -z₀ * W_D a 0 y₀ z₀ + z₀ * 0 ^ 2 + (Finset.univ.prod a - Finset.univ.prod a) ^ 2 := by
                    ring
              _ = 0 := hm
          exact (mul_eq_zero.mp hzw).resolve_left (neg_ne_zero.mpr hz0ne)
        have hsum0 : Finset.univ.sum (fun k : Fin N =>
            (Finset.univ.erase k).prod (fun l => z₀ + a l ^ 2)) = 0 := by
          apply Finset.sum_eq_zero
          intro k _
          by_cases hki : k = i
          · subst hki
            apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩)
            dsimp only [z₀]; rw [← hsq]; ring
          · apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hki, Finset.mem_univ i⟩)
            dsimp only [z₀]; ring
        have hm := W_D_master_deriv_id a 0 y₀ z₀
        rw [hW0, hy0, hsum0] at hm
        have hzd : z₀ * (y₀ ^ 2 - dQ_D_dz a z₀) = 0 := by
          simpa using hm
        exact (mul_eq_zero.mp hzd).resolve_left hz0ne

private lemma isSingular_F_D_vec_iff {K : Type} [CommRing K] [IsDomain K] (h2 : (2 : K) ≠ 0)
    {N : ℕ} (a : Fin N → K) (m : K) (hm : ∃ m_inv : K, m * m_inv = 1) :
    IsSingular_F_D_vec a m ↔ ∃ i : Fin N, a i = m ∨ a i = -m := by
  constructor
  · rintro ⟨x, y, z, t, hF, hx, hy, _, hX⟩
    have hx0 : x = 0 := (mul_eq_zero.mp hx).resolve_left h2
    have hyz : y * z - Finset.univ.prod a = 0 := by
      have hfac : 2 * (y * z - Finset.univ.prod a) = 0 := by
        calc 2 * (y * z - Finset.univ.prod a) = 2 * y * z - 2 * Finset.univ.prod a := by ring
          _ = 0 := hy
      exact (mul_eq_zero.mp hfac).resolve_left h2
    have hW0 : W_D a x y z = 0 := by
      unfold F_D_vec at hF
      rw [hX, mul_zero, add_zero] at hF
      exact hF
    have hzval : z = -(m ^ 2) := eq_neg_of_add_eq_zero_left hX
    have hprod0 : Finset.univ.prod (fun i => z + a i ^ 2) = 0 := by
      rw [← W_D_master_prod_id a x y z, hW0, hx0, hyz]
      ring
    rcases Finset.prod_eq_zero_iff.mp hprod0 with ⟨i, _, hi⟩
    rw [hzval] at hi
    have hdiff : (a i - m) * (a i + m) = 0 := by
      calc (a i - m) * (a i + m) = -(m ^ 2) + a i ^ 2 := by ring
        _ = 0 := hi
    rcases mul_eq_zero.mp hdiff with h1 | h2'
    · exact ⟨i, Or.inl (sub_eq_zero.mp h1)⟩
    · exact ⟨i, Or.inr (eq_neg_of_add_eq_zero_left h2')⟩
  · rintro ⟨i, hi⟩
    rcases hm with ⟨m_inv, hminv⟩
    have hsq : a i ^ 2 = m ^ 2 := by
      rcases hi with h1 | h2'
      · rw [h1]
      · rw [h2']; ring
    have hmne : m ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hminv
      exact zero_ne_one hminv
    let z₀ : K := -(m ^ 2)
    let y₀ : K := -(Finset.univ.prod a) * m_inv ^ 2
    have hyz0 : y₀ * z₀ = Finset.univ.prod a := by
      dsimp only [y₀, z₀]
      calc -(Finset.univ.prod a) * m_inv ^ 2 * -(m ^ 2)
          = Finset.univ.prod a * (m * m_inv) ^ 2 := by ring
        _ = Finset.univ.prod a := by rw [hminv]; ring
    have hy0 : 2 * y₀ * z₀ - 2 * Finset.univ.prod a = 0 := by
      calc 2 * y₀ * z₀ - 2 * Finset.univ.prod a = 2 * (y₀ * z₀) - 2 * Finset.univ.prod a := by ring
        _ = 0 := by rw [hyz0, sub_self]
    have hz0ne : z₀ ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 hmne)
    have hprod0 : Finset.univ.prod (fun k => z₀ + a k ^ 2) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      dsimp only [z₀]; rw [hsq]; ring
    have hW0 : W_D a 0 y₀ z₀ = 0 := by
      have hm' := W_D_master_prod_id a 0 y₀ z₀
      rw [hprod0, hyz0] at hm'
      have hzw : (-z₀) * W_D a 0 y₀ z₀ = 0 := by
        calc (-z₀) * W_D a 0 y₀ z₀
            = -z₀ * W_D a 0 y₀ z₀ + z₀ * 0 ^ 2 + (Finset.univ.prod a - Finset.univ.prod a) ^ 2 := by
                ring
          _ = 0 := hm'
      exact (mul_eq_zero.mp hzw).resolve_left (neg_ne_zero.mpr hz0ne)
    refine ⟨0, y₀, z₀, -(y₀ ^ 2 - dQ_D_dz a z₀), ?_, by ring, hy0, by ring, ?_⟩
    · unfold F_D_vec X_D_vec
      rw [hW0]
      dsimp only [z₀]
      ring
    · unfold X_D_vec
      dsimp only [z₀]
      ring

end OMA.P_mo_69772

theorem OMA.solution : type_of% @OMA.S_mo_69772.main := by
  intro K _ _ h2
  refine ⟨?_, ?_⟩
  · intro N a
    refine ⟨fun σ x₁ x₂ x₃ => OMA.P_mo_69772.W_A_weyl a σ x₁ x₂ x₃,
      fun x₁ x₂ x₃ => OMA.P_mo_69772.W_A_zero x₁ x₂ x₃,
      OMA.P_mo_69772.isSingular_A_iff h2 a,
      fun m => OMA.P_mo_69772.isSingular_F_A_fund_iff h2 a m⟩
  · intro N hN a
    refine ⟨fun σ ε hε hprod x y z => OMA.P_mo_69772.W_D_weyl a σ ε hε hprod x y z,
      fun x y z => OMA.P_mo_69772.W_D_zero_param (by omega) x y z,
      OMA.P_mo_69772.isSingular_D_iff h2 a,
      fun m hm => OMA.P_mo_69772.isSingular_F_D_vec_iff h2 a m hm⟩
