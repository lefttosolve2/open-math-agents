import OMAReductions.R_mo_316709_R1_H2_R1
import Mathlib

/-!
# Step `mo-316709.R1.H2.R1.H1`: Sun's disjoint-coset conjecture for `k = 3` and `k = 4`

We prove `OMA.R_mo_316709_R1_H2_R1.H1`: if `k ∈ {3, 4}` left cosets `a_i H_i` in a finite group `G`
are pairwise disjoint, then `gcd([G : H_i], [G : H_j]) ≥ k` for some `i < j`.

This formalizes Wan-Jie Zhu's elementary proof (*On Sun's conjecture concerning disjoint cosets*,
Int. J. Mod. Math. 3 (2008), no. 2, 197–206, arXiv:0807.2207), adapted directly to finite groups
via cardinality identities for subgroup products and inclusion-exclusion on `G × G × G`:

* **`k = 3`**: Assuming all pairwise index gcds are `< 3`, the `k = 2` bound forces every pairwise
  gcd to equal `2`. Writing `[G : H_i] = 2 q_i` with `q_i` pairwise coprime forces
  `[G : H_i ∩ H_j] = 2 q_i q_j`, so each `H_i` factors as `(H_i ∩ H_j)(H_i ∩ H_k)` in both orders.
  Then `M = H_0 ⊔ H_1` has carrier `H_i H_j` for all `i ≠ j` and index `2`, yet `a_0 M, a_1 M, a_2 M`
  are three pairwise disjoint left cosets of `M`, a contradiction.
* **`k = 4`**: Assuming all pairwise index gcds are `< 4`, the `k = 2` and `k = 3` cases force
  every pairwise gcd to equal `3`. Writing `[G : H_i] = 3 q_i` with `q_i` pairwise coprime,
  `[G : H_i ∩ H_j] = 3 q_i q_j r_{ij}` (`r_{ij} ∈ {1, 2}`), and
  `[G : H_i ∩ H_j ∩ H_k] = 3 q_i q_j q_k r_{ijk}`, inclusion-exclusion on `G × G × G` yields
  `3 (r_{ij} + r_{ik} + r_{jk}) + r_{ijk} < 9 + r_{ij} r_{ik} + r_{ij} r_{jk} + r_{ik} r_{jk}`.
  Permuting so `q_0, q_1, q_2` are odd splits into two cases:
  - Case 1 (`r_{01} = r_{02} = r_{12} = 1`): `M = H_0 ⊔ H_1` has index `3` and satisfies
    `M = H_i H_j` (`i, j ∈ {0, 1, 2}`) and `M ⊆ H_3 H_i`, yielding `4` pairwise disjoint cosets of `M`.
  - Case 2 (`r_{01} = r_{02} = r_{12} = r_{012} = 2`): all `r_{i3}` and `r_{ij3}` coincide, so the
    four triple intersections `T_m = ⋂_{s ≠ m} H_s` pairwise commute with `T_m T_n = H_i ∩ H_j`.
    Setting `K_k = ⨆_{m ≠ k} T_m ≤ H_k` and `M = ⨆_m T_m` gives `[H_k : K_k] = 2` (`k = 0, 1, 2`),
    `[G : M] = 6`, `M = K_i K_j`, and `K_i ∩ K_j = H_i ∩ H_j` for all `i ≠ j`. Splitting each
    `a_k H_k` (`k = 0, 1, 2`) into `a_k K_k` and `a_k g_k K_k` lifts to `7` pairwise disjoint cosets
    of `M`, contradicting `[G : M] = 6`.

Credits:
* Statement `mo-316709`: `@JamesSlash`
* Reduction `mo-316709.R1` and proof `mo-316709.R1.H1`: Marcus Buffett
* Reduction `mo-316709.R1.H2.R1` (including `DisjointCosetsLargeIndices.sum_card_le`): `@BulletproofXXII`
-/

namespace OMA.P316709_H1

open scoped Pointwise

/-! ### Small `Fin` and arithmetic helpers -/

private theorem fin3_eq (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases i with ⟨n, hn⟩
  have h : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases h with rfl | rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Or.inl (Fin.ext rfl))
  · exact Or.inr (Or.inr (Fin.ext rfl))

private theorem fin4_eq (i : Fin 4) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by
  rcases i with ⟨n, hn⟩
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Or.inl (Fin.ext rfl))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext rfl)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext rfl)))

private theorem fin4_ne3_eq {i : Fin 4} (hi : i ≠ 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  rcases fin4_eq i with rfl | rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)
  · exact absurd rfl hi

private theorem fin7_eq (i : Fin 7) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
  rcases i with ⟨n, hn⟩
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl (Fin.ext rfl)
  · exact Or.inr (Or.inl (Fin.ext rfl))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext rfl)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext rfl))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext rfl)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (Fin.ext rfl))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Fin.ext rfl))))))

private theorem fin7_owner_eq (p q : Fin 7) (hpq : p ≠ q) (h : p.val % 4 = q.val % 4) :
    (p = 0 ∧ q = 4) ∨ (p = 4 ∧ q = 0) ∨
    (p = 1 ∧ q = 5) ∨ (p = 5 ∧ q = 1) ∨
    (p = 2 ∧ q = 6) ∨ (p = 6 ∧ q = 2) := by
  rcases p with ⟨a, ha⟩
  rcases q with ⟨b, hb⟩
  dsimp only at h
  have hne : a ≠ b := fun hab => hpq (Fin.ext hab)
  have hcases : (a = 0 ∧ b = 4) ∨ (a = 4 ∧ b = 0) ∨
      (a = 1 ∧ b = 5) ∨ (a = 5 ∧ b = 1) ∨
      (a = 2 ∧ b = 6) ∨ (a = 6 ∧ b = 2) := by omega
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inl ⟨Fin.ext rfl, Fin.ext rfl⟩
  · exact Or.inr (Or.inl ⟨Fin.ext rfl, Fin.ext rfl⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨Fin.ext rfl, Fin.ext rfl⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext rfl, Fin.ext rfl⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨Fin.ext rfl, Fin.ext rfl⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨Fin.ext rfl, Fin.ext rfl⟩))))

private theorem coprime_two_left_of_not_dvd {n : ℕ} (h : ¬ (2 ∣ n)) : Nat.Coprime 2 n := by
  have hd : Nat.gcd 2 n ∣ 2 := Nat.gcd_dvd_left 2 n
  have hpos : 0 < Nat.gcd 2 n := Nat.gcd_pos_of_pos_left n (by omega)
  have hle : Nat.gcd 2 n ≤ 2 := Nat.le_of_dvd (by omega) hd
  have hne2 : Nat.gcd 2 n ≠ 2 := fun h2 => h (h2 ▸ Nat.gcd_dvd_right 2 n)
  show Nat.gcd 2 n = 1
  omega

private theorem dvd_mul_two_of_coprime {m a b N : ℕ} (hm : 0 < m)
    (hab : Nat.Coprime a b) (ha : m * a ∣ N) (hb : m * b ∣ N) :
    m * a * b ∣ N := by
  obtain ⟨M, rfl⟩ := dvd_trans (Nat.dvd_mul_right m a) ha
  have ha' : a ∣ M := Nat.dvd_of_mul_dvd_mul_left hm ha
  have hb' : b ∣ M := Nat.dvd_of_mul_dvd_mul_left hm hb
  have hab' : a * b ∣ M := hab.mul_dvd_of_dvd_of_dvd ha' hb'
  have h := Nat.mul_dvd_mul_left m hab'
  simpa only [mul_assoc] using h

private theorem dvd_mul_three_of_coprime {m a b c N : ℕ} (hm : 0 < m)
    (hab : Nat.Coprime a b) (hac : Nat.Coprime a c) (hbc : Nat.Coprime b c)
    (ha : m * a ∣ N) (hb : m * b ∣ N) (hc : m * c ∣ N) :
    m * a * b * c ∣ N := by
  obtain ⟨M, rfl⟩ := dvd_trans (Nat.dvd_mul_right m a) ha
  have ha' : a ∣ M := Nat.dvd_of_mul_dvd_mul_left hm ha
  have hb' : b ∣ M := Nat.dvd_of_mul_dvd_mul_left hm hb
  have hc' : c ∣ M := Nat.dvd_of_mul_dvd_mul_left hm hc
  have hab' : a * b ∣ M := hab.mul_dvd_of_dvd_of_dvd ha' hb'
  have habc' : a * b * c ∣ M := (hac.mul_left hbc).mul_dvd_of_dvd_of_dvd hab' hc'
  have h := Nat.mul_dvd_mul_left m habc'
  simpa only [mul_assoc] using h

/-! ### Subgroup products, cardinalities, and disjointness lifting -/

private theorem ncard_coe_subgroup {G : Type*} [Group G] (H : Subgroup G) :
    (H : Set G).ncard = Nat.card H := by
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr
    (Equiv.subtypeEquivRight fun x : G => (SetLike.mem_coe : x ∈ (H : Set G) ↔ x ∈ H))

private theorem card_mul_le_of_disjoint_cosets {G : Type*} [Group G] [Finite G] {m : ℕ}
    (M : Subgroup G) (b : Fin m → G)
    (hdisj : Pairwise (fun i j => Disjoint (b i • (M : Set G)) (b j • (M : Set G)))) :
    m * Nat.card M ≤ Nat.card G := by
  have h := DisjointCosetsLargeIndices.sum_card_le (fun _ : Fin m => M) b hdisj
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
  exact h

/-- Product-intersection cardinality formula `|H K| * |H ∩ K| = |H| * |K|`. -/
private theorem card_mul_mul_card_inf {G : Type*} [Group G] (H K : Subgroup G) :
    ((H : Set G) * (K : Set G)).ncard * Nat.card (H ⊓ K : Subgroup G) =
      Nat.card H * Nat.card K := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_prod, ← Nat.card_prod]
  have hex (x : ↥((H : Set G) * (K : Set G))) : ∃ p : H × K, (p.1 : G) * (p.2 : G) = x.1 := by
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp x.2
    exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab⟩
  let sec (x : ↥((H : Set G) * (K : Set G))) : H × K := Classical.choose (hex x)
  have hsec (x : ↥((H : Set G) * (K : Set G))) :
      ((sec x).1 : G) * ((sec x).2 : G) = x.1 := Classical.choose_spec (hex x)
  refine Nat.card_congr
    { toFun := fun ⟨x, t⟩ =>
        (⟨((sec x).1 : G) * (t : G), H.mul_mem (sec x).1.2 (Subgroup.mem_inf.mp t.2).1⟩,
         ⟨(t : G)⁻¹ * ((sec x).2 : G), K.mul_mem (K.inv_mem (Subgroup.mem_inf.mp t.2).2) (sec x).2.2⟩)
      invFun := fun ⟨a, b⟩ =>
        let x : ↥((H : Set G) * (K : Set G)) := ⟨(a : G) * (b : G), Set.mul_mem_mul a.2 b.2⟩
        have htk : ((sec x).1 : G)⁻¹ * (a : G) = ((sec x).2 : G) * (b : G)⁻¹ := by
          have h1 : ((sec x).1 : G) * ((sec x).2 : G) = (a : G) * (b : G) := hsec x
          calc ((sec x).1 : G)⁻¹ * (a : G)
              = (((sec x).1 : G)⁻¹ * (a : G)) * (b : G) * (b : G)⁻¹ := (mul_inv_cancel_right _ _).symm
            _ = ((sec x).1 : G)⁻¹ * ((a : G) * (b : G)) * (b : G)⁻¹ := by
                rw [mul_assoc ((sec x).1 : G)⁻¹ (a : G) (b : G)]
            _ = ((sec x).1 : G)⁻¹ * (((sec x).1 : G) * ((sec x).2 : G)) * (b : G)⁻¹ := by rw [h1]
            _ = ((sec x).2 : G) * (b : G)⁻¹ := by rw [inv_mul_cancel_left]
        ⟨x, ⟨((sec x).1 : G)⁻¹ * (a : G),
          Subgroup.mem_inf.mpr ⟨H.mul_mem (H.inv_mem (sec x).1.2) a.2,
            htk.symm ▸ K.mul_mem (sec x).2.2 (K.inv_mem b.2)⟩⟩⟩
      left_inv := fun ⟨x, t⟩ => by
        have hx : (⟨((sec x).1 : G) * (t : G) * ((t : G)⁻¹ * ((sec x).2 : G)),
            Set.mul_mem_mul (H.mul_mem (sec x).1.2 (Subgroup.mem_inf.mp t.2).1)
              (K.mul_mem (K.inv_mem (Subgroup.mem_inf.mp t.2).2) (sec x).2.2)⟩ :
            ↥((H : Set G) * (K : Set G))) = x := by
          apply Subtype.ext
          calc ((sec x).1 : G) * (t : G) * ((t : G)⁻¹ * ((sec x).2 : G))
              = ((sec x).1 : G) * ((t : G) * (t : G)⁻¹) * ((sec x).2 : G) := by
                simp only [mul_assoc]
            _ = ((sec x).1 : G) * ((sec x).2 : G) := by rw [mul_inv_cancel, mul_one]
            _ = x.1 := hsec x
        apply Prod.ext
        · exact hx
        · apply Subtype.ext
          exact (congrArg (fun y => ((sec y).1 : G)⁻¹ * (((sec x).1 : G) * (t : G))) hx).trans
            (inv_mul_cancel_left ((sec x).1 : G) (t : G))
      right_inv := fun ⟨a, b⟩ => by
        let x : ↥((H : Set G) * (K : Set G)) := ⟨(a : G) * (b : G), Set.mul_mem_mul a.2 b.2⟩
        apply Prod.ext
        · apply Subtype.ext
          exact mul_inv_cancel_left ((sec x).1 : G) (a : G)
        · apply Subtype.ext
          calc (((sec x).1 : G)⁻¹ * (a : G))⁻¹ * ((sec x).2 : G)
              = (a : G)⁻¹ * ((sec x).1 : G) * ((sec x).2 : G) := by rw [mul_inv_rev, inv_inv]
            _ = (a : G)⁻¹ * (((sec x).1 : G) * ((sec x).2 : G)) := mul_assoc _ _ _
            _ = (a : G)⁻¹ * ((a : G) * (b : G)) := by rw [hsec x]
            _ = (b : G) := inv_mul_cancel_left (a : G) (b : G) }

private theorem ncard_mul_mul_indices {G : Type*} [Group G] [Finite G] (H K : Subgroup G) :
    ((H : Set G) * (K : Set G)).ncard * H.index * K.index =
      Nat.card G * (H ⊓ K).index := by
  have h1 := card_mul_mul_card_inf H K
  have hH : H.index * Nat.card H = Nat.card G := H.index_mul_card
  have hK : K.index * Nat.card K = Nat.card G := K.index_mul_card
  have hHK : (H ⊓ K).index * Nat.card (H ⊓ K : Subgroup G) = Nat.card G := (H ⊓ K).index_mul_card
  have hpos : 0 < Nat.card (H ⊓ K : Subgroup G) := Nat.card_pos
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc ((H : Set G) * (K : Set G)).ncard * H.index * K.index * Nat.card (H ⊓ K : Subgroup G)
      = ((H : Set G) * (K : Set G)).ncard * Nat.card (H ⊓ K : Subgroup G) * (H.index * K.index) := by
        ring
    _ = Nat.card H * Nat.card K * (H.index * K.index) := by rw [h1]
    _ = (H.index * Nat.card H) * (K.index * Nat.card K) := by ring
    _ = Nat.card G * Nat.card G := by rw [hH, hK]
    _ = Nat.card G * ((H ⊓ K).index * Nat.card (H ⊓ K : Subgroup G)) := by rw [hHK]
    _ = Nat.card G * (H ⊓ K).index * Nat.card (H ⊓ K : Subgroup G) := by ring

private theorem notMem_mul_of_disjoint {G : Type*} [Group G]
    {H K : Subgroup G} {a b : G}
    (hdisj : Disjoint (a • (H : Set G)) (b • (K : Set G))) :
    a⁻¹ * b ∉ (H : Set G) * (K : Set G) := by
  intro hmem
  obtain ⟨h, hh, k, hk, hhk⟩ := Set.mem_mul.mp hmem
  have h1 : a * h * k = b := by rw [mul_assoc, hhk, mul_inv_cancel_left]
  have h2 : a * h = b * k⁻¹ := by
    calc a * h = a * h * k * k⁻¹ := (mul_inv_cancel_right _ _).symm
      _ = b * k⁻¹ := by rw [h1]
  exact Set.disjoint_left.mp hdisj (mem_leftCoset a hh) (h2.symm ▸ mem_leftCoset b (K.inv_mem hk))

private theorem index_inf_lt_of_disjoint {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} {a b : G}
    (hdisj : Disjoint (a • (H : Set G)) (b • (K : Set G))) :
    (H ⊓ K).index < H.index * K.index := by
  have hne : (H : Set G) * (K : Set G) ≠ Set.univ := fun heq =>
    notMem_mul_of_disjoint hdisj (heq.symm ▸ Set.mem_univ (a⁻¹ * b))
  have hlt : ((H : Set G) * (K : Set G)).ncard < Nat.card G := Set.ncard_lt_card hne
  have hHpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hKpos : 0 < K.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hmul : Nat.card G * (H ⊓ K).index < Nat.card G * (H.index * K.index) := by
    calc Nat.card G * (H ⊓ K).index
        = ((H : Set G) * (K : Set G)).ncard * (H.index * K.index) := by
          rw [← mul_assoc, ncard_mul_mul_indices H K]
      _ < Nat.card G * (H.index * K.index) :=
          Nat.mul_lt_mul_of_pos_right hlt (Nat.mul_pos hHpos hKpos)
  exact Nat.lt_of_mul_lt_mul_left hmul

private theorem two_le_gcd_of_disjoint {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} {a b : G}
    (hdisj : Disjoint (a • (H : Set G)) (b • (K : Set G))) :
    2 ≤ Nat.gcd H.index K.index := by
  have hHpos : 0 < H.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hgpos : 0 < Nat.gcd H.index K.index := Nat.gcd_pos_of_pos_left K.index hHpos
  have hne1 : Nat.gcd H.index K.index ≠ 1 := by
    intro hcop
    have hdvd : H.index * K.index ∣ (H ⊓ K).index :=
      Nat.Coprime.mul_dvd_of_dvd_of_dvd hcop
        (Subgroup.index_dvd_of_le inf_le_left) (Subgroup.index_dvd_of_le inf_le_right)
    have hinf_pos : 0 < (H ⊓ K).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hle : H.index * K.index ≤ (H ⊓ K).index := Nat.le_of_dvd hinf_pos hdvd
    exact Nat.not_lt_of_ge hle (index_inf_lt_of_disjoint hdisj)
  omega

/-- Coprime relative indices inside an ambient subgroup `M` force `A * B = M`. -/
private theorem mul_eq_of_coprime_index_div {G : Type*} [Group G] [Finite G]
    {A B M : Subgroup G} (hA : A ≤ M) (hB : B ≤ M)
    (dA dB : ℕ) (hdA : M.index * dA = A.index) (hdB : M.index * dB = B.index)
    (hcop : Nat.Coprime dA dB) :
    (A : Set G) * (B : Set G) = (M : Set G) := by
  have hsub : (A : Set G) * (B : Set G) ⊆ (M : Set G) :=
    Subgroup.mul_subset (fun _ hx => hA hx) (fun _ hx => hB hx)
  refine Set.eq_of_subset_of_ncard_le hsub ?_ (Set.toFinite _)
  have hMpos : 0 < M.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hApos : 0 < A.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hBpos : 0 < B.index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hABpos : 0 < (A ⊓ B).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
  have hdApos : 0 < dA := by
    by_contra h0
    have : dA = 0 := by omega
    rw [this, mul_zero] at hdA
    omega
  have hdBpos : 0 < dB := by
    by_contra h0
    have : dB = 0 := by omega
    rw [this, mul_zero] at hdB
    omega
  obtain ⟨dAB, hdAB⟩ := Subgroup.index_dvd_of_le (inf_le_left.trans hA : A ⊓ B ≤ M)
  have hdABpos : 0 < dAB := by
    by_contra h0
    have : dAB = 0 := by omega
    rw [this, mul_zero] at hdAB
    omega
  have hdA_dvd : dA ∣ dAB := by
    have h1 : A.index ∣ (A ⊓ B).index := Subgroup.index_dvd_of_le inf_le_left
    rw [← hdA, hdAB] at h1
    exact Nat.dvd_of_mul_dvd_mul_left hMpos h1
  have hdB_dvd : dB ∣ dAB := by
    have h1 : B.index ∣ (A ⊓ B).index := Subgroup.index_dvd_of_le inf_le_right
    rw [← hdB, hdAB] at h1
    exact Nat.dvd_of_mul_dvd_mul_left hMpos h1
  have hprod_le : dA * dB ≤ dAB :=
    Nat.le_of_dvd hdABpos (hcop.mul_dvd_of_dvd_of_dvd hdA_dvd hdB_dvd)
  have hcard := ncard_mul_mul_indices A B
  rw [← hdA, ← hdB, hdAB] at hcard
  have hMcard : M.index * Nat.card M = Nat.card G := M.index_mul_card
  have hle_mul : Nat.card M * (M.index * M.index * (dA * dB)) ≤
      ((A : Set G) * (B : Set G)).ncard * (M.index * M.index * (dA * dB)) := by
    calc Nat.card M * (M.index * M.index * (dA * dB))
        ≤ Nat.card M * (M.index * M.index * dAB) :=
          Nat.mul_le_mul_left (Nat.card M) (Nat.mul_le_mul_left (M.index * M.index) hprod_le)
      _ = (M.index * Nat.card M) * (M.index * dAB) := by ring
      _ = Nat.card G * (M.index * dAB) := by rw [hMcard]
      _ = ((A : Set G) * (B : Set G)).ncard * (M.index * dA) * (M.index * dB) := hcard.symm
      _ = ((A : Set G) * (B : Set G)).ncard * (M.index * M.index * (dA * dB)) := by ring
  have hfac_pos : 0 < M.index * M.index * (dA * dB) :=
    Nat.mul_pos (Nat.mul_pos hMpos hMpos) (Nat.mul_pos hdApos hdBpos)
  rw [ncard_coe_subgroup M]
  exact Nat.le_of_mul_le_mul_right hle_mul hfac_pos

private theorem coe_sup_eq_mul {G : Type*} [Group G] (H K : Subgroup G)
    (hcomm : (H : Set G) * (K : Set G) = (K : Set G) * (H : Set G)) :
    ((H ⊔ K : Subgroup G) : Set G) = (H : Set G) * (K : Set G) := by
  rw [Subgroup.sup_eq_closure_mul]
  refine Set.Subset.antisymm (fun x hx => ?_) Subgroup.subset_closure
  induction hx using Subgroup.closure_induction'' with
  | one => exact ⟨1, H.one_mem, 1, K.one_mem, mul_one 1⟩
  | mem _ hx => exact hx
  | inv_mem x hx =>
    obtain ⟨h, hh, k, hk, rfl⟩ := Set.mem_mul.mp hx
    have hkh : k⁻¹ * h⁻¹ ∈ (K : Set G) * (H : Set G) :=
      Set.mul_mem_mul (K.inv_mem hk) (H.inv_mem hh)
    rw [← hcomm] at hkh
    simpa only [mul_inv_rev] using hkh
  | mul x y _ _ hx hy =>
    obtain ⟨h₁, hh₁, k₁, hk₁, rfl⟩ := Set.mem_mul.mp hx
    obtain ⟨h₂, hh₂, k₂, hk₂, rfl⟩ := Set.mem_mul.mp hy
    have hkh : k₁ * h₂ ∈ (K : Set G) * (H : Set G) := Set.mul_mem_mul hk₁ hh₂
    rw [← hcomm] at hkh
    obtain ⟨h', hh', k', hk', hkh'⟩ := Set.mem_mul.mp hkh
    refine ⟨h₁ * h', H.mul_mem hh₁ hh', k' * k₂, K.mul_mem hk' hk₂, ?_⟩
    calc (h₁ * h') * (k' * k₂)
        = h₁ * (h' * k') * k₂ := by simp only [mul_assoc]
      _ = h₁ * (k₁ * h₂) * k₂ := by rw [hkh']
      _ = (h₁ * k₁) * (h₂ * k₂) := by simp only [mul_assoc]

private theorem coe_sup3_eq_mul {G : Type*} [Group G] (A B C : Subgroup G)
    (hab : (A : Set G) * (B : Set G) = (B : Set G) * (A : Set G))
    (hac : (A : Set G) * (C : Set G) = (C : Set G) * (A : Set G))
    (hbc : (B : Set G) * (C : Set G) = (C : Set G) * (B : Set G)) :
    ((A ⊔ B ⊔ C : Subgroup G) : Set G) = (A : Set G) * (B : Set G) * (C : Set G) := by
  have hAB : ((A ⊔ B : Subgroup G) : Set G) = (A : Set G) * (B : Set G) := coe_sup_eq_mul A B hab
  have hAB_C : ((A ⊔ B : Subgroup G) : Set G) * (C : Set G) =
      (C : Set G) * ((A ⊔ B : Subgroup G) : Set G) := by
    rw [hAB, mul_assoc, hbc, ← mul_assoc, hac, mul_assoc]
  rw [coe_sup_eq_mul (A ⊔ B) C hAB_C, hAB]

private theorem coe_sup4_eq_mul {G : Type*} [Group G] (A B C D : Subgroup G)
    (hab : (A : Set G) * (B : Set G) = (B : Set G) * (A : Set G))
    (hac : (A : Set G) * (C : Set G) = (C : Set G) * (A : Set G))
    (had : (A : Set G) * (D : Set G) = (D : Set G) * (A : Set G))
    (hbc : (B : Set G) * (C : Set G) = (C : Set G) * (B : Set G))
    (hbd : (B : Set G) * (D : Set G) = (D : Set G) * (B : Set G))
    (hcd : (C : Set G) * (D : Set G) = (D : Set G) * (C : Set G)) :
    ((A ⊔ B ⊔ C ⊔ D : Subgroup G) : Set G) =
      (A : Set G) * (B : Set G) * (C : Set G) * (D : Set G) := by
  have hABC : ((A ⊔ B ⊔ C : Subgroup G) : Set G) = (A : Set G) * (B : Set G) * (C : Set G) :=
    coe_sup3_eq_mul A B C hab hac hbc
  have hABC_D : ((A ⊔ B ⊔ C : Subgroup G) : Set G) * (D : Set G) =
      (D : Set G) * ((A ⊔ B ⊔ C : Subgroup G) : Set G) := by
    rw [hABC]
    calc (A : Set G) * (B : Set G) * (C : Set G) * (D : Set G)
        = (A : Set G) * (B : Set G) * ((C : Set G) * (D : Set G)) := by simp only [mul_assoc]
      _ = (A : Set G) * (B : Set G) * ((D : Set G) * (C : Set G)) := by rw [hcd]
      _ = (A : Set G) * ((B : Set G) * (D : Set G)) * (C : Set G) := by simp only [mul_assoc]
      _ = (A : Set G) * ((D : Set G) * (B : Set G)) * (C : Set G) := by rw [hbd]
      _ = ((A : Set G) * (D : Set G)) * (B : Set G) * (C : Set G) := by simp only [mul_assoc]
      _ = ((D : Set G) * (A : Set G)) * (B : Set G) * (C : Set G) := by rw [had]
      _ = (D : Set G) * ((A : Set G) * (B : Set G) * (C : Set G)) := by simp only [mul_assoc]
  rw [coe_sup_eq_mul (A ⊔ B ⊔ C) D hABC_D, hABC]

private theorem disjoint_coset_of_subset_mul {G : Type*} [Group G]
    {M H K : Subgroup G} {x y : G}
    (hsub : (M : Set G) ⊆ (H : Set G) * (K : Set G))
    (hdisj : Disjoint (x • (H : Set G)) (y • (K : Set G))) :
    Disjoint (x • (M : Set G)) (y • (M : Set G)) := by
  rw [Set.disjoint_left]
  intro z hzx hzy
  have hxz : x⁻¹ * z ∈ M := (mem_leftCoset_iff x).mp hzx
  have hyz : y⁻¹ * z ∈ M := (mem_leftCoset_iff y).mp hzy
  have hxy : x⁻¹ * y ∈ M := by
    have h1 := M.mul_mem hxz (M.inv_mem hyz)
    simpa only [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] using h1
  exact notMem_mul_of_disjoint hdisj (hsub hxy)

/-! ### The case `k = 3` (Zhu, Theorem 2.2) -/

private theorem sun_three {G : Type*} [Group G] [Finite G]
    (H : Fin 3 → Subgroup G) (a : Fin 3 → G)
    (hdisj : Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G)))) :
    ∃ i j : Fin 3, i < j ∧ 3 ≤ Nat.gcd (H i).index (H j).index := by
  by_contra hnot
  have hlt : ∀ i j : Fin 3, i ≠ j → Nat.gcd (H i).index (H j).index < 3 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact lt_of_not_ge fun hge => hnot ⟨i, j, h, hge⟩
    · rw [Nat.gcd_comm]
      exact lt_of_not_ge fun hge => hnot ⟨j, i, h, hge⟩
  have hgcd : ∀ i j : Fin 3, i ≠ j → Nat.gcd (H i).index (H j).index = 2 := by
    intro i j hij
    have h2 := two_le_gcd_of_disjoint (hdisj hij)
    have h3 := hlt i j hij
    omega
  let q : Fin 3 → ℕ := fun i => (H i).index / 2
  have hdvd2 : ∀ i : Fin 3, 2 ∣ (H i).index := by
    intro i
    rcases fin3_eq i with rfl | rfl | rfl
    · have h := Nat.gcd_dvd_left (H 0).index (H 1).index; rwa [hgcd 0 1 (by decide)] at h
    · have h := Nat.gcd_dvd_left (H 1).index (H 0).index; rwa [hgcd 1 0 (by decide)] at h
    · have h := Nat.gcd_dvd_left (H 2).index (H 0).index; rwa [hgcd 2 0 (by decide)] at h
  have hidx : ∀ i : Fin 3, (H i).index = 2 * q i := fun i =>
    (Nat.mul_div_cancel' (hdvd2 i)).symm
  have hqpos : ∀ i : Fin 3, 0 < q i := by
    intro i
    have hpos : 0 < (H i).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have := hidx i
    omega
  have hqcop : ∀ i j : Fin 3, i ≠ j → Nat.Coprime (q i) (q j) := by
    intro i j hij
    have h := hgcd i j hij
    rw [hidx i, hidx j, Nat.gcd_mul_left] at h
    show Nat.gcd (q i) (q j) = 1
    omega
  have hinf : ∀ i j : Fin 3, i ≠ j → (H i ⊓ H j).index = 2 * q i * q j := by
    intro i j hij
    have hdvd : 2 * q i * q j ∣ (H i ⊓ H j).index :=
      dvd_mul_two_of_coprime (by omega) (hqcop i j hij)
        (hidx i ▸ Subgroup.index_dvd_of_le inf_le_left)
        (hidx j ▸ Subgroup.index_dvd_of_le inf_le_right)
    obtain ⟨r, hr⟩ := hdvd
    have hinf_pos : 0 < (H i ⊓ H j).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hrpos : 0 < r := by
      by_contra h0
      have : r = 0 := by omega
      rw [this, mul_zero] at hr
      omega
    have hlt_inf := index_inf_lt_of_disjoint (hdisj hij)
    rw [hr, hidx i, hidx j] at hlt_inf
    have hlt' : (2 * q i * q j) * r < (2 * q i * q j) * 2 := by
      calc (2 * q i * q j) * r < (2 * q i) * (2 * q j) := hlt_inf
        _ = (2 * q i * q j) * 2 := by ring
    have hrlt : r < 2 := Nat.lt_of_mul_lt_mul_left hlt'
    have hr1 : r = 1 := by omega
    rw [hr, hr1, mul_one]
  let A : Subgroup G := H 0 ⊓ H 1
  let B : Subgroup G := H 0 ⊓ H 2
  let C : Subgroup G := H 1 ⊓ H 2
  have hAB : (A : Set G) * (B : Set G) = (H 0 : Set G) :=
    mul_eq_of_coprime_index_div inf_le_left inf_le_left (q 1) (q 2)
      (by rw [hidx 0, hinf 0 1 (by decide)])
      (by rw [hidx 0, hinf 0 2 (by decide)])
      (hqcop 1 2 (by decide))
  have hBA : (B : Set G) * (A : Set G) = (H 0 : Set G) :=
    mul_eq_of_coprime_index_div inf_le_left inf_le_left (q 2) (q 1)
      (by rw [hidx 0, hinf 0 2 (by decide)])
      (by rw [hidx 0, hinf 0 1 (by decide)])
      (hqcop 2 1 (by decide))
  have hAC : (A : Set G) * (C : Set G) = (H 1 : Set G) :=
    mul_eq_of_coprime_index_div inf_le_right inf_le_left (q 0) (q 2)
      (by rw [hidx 1, hinf 0 1 (by decide)]; ring)
      (by rw [hidx 1, hinf 1 2 (by decide)])
      (hqcop 0 2 (by decide))
  have hCA : (C : Set G) * (A : Set G) = (H 1 : Set G) :=
    mul_eq_of_coprime_index_div inf_le_left inf_le_right (q 2) (q 0)
      (by rw [hidx 1, hinf 1 2 (by decide)])
      (by rw [hidx 1, hinf 0 1 (by decide)]; ring)
      (hqcop 2 0 (by decide))
  have hBC : (B : Set G) * (C : Set G) = (H 2 : Set G) :=
    mul_eq_of_coprime_index_div inf_le_right inf_le_right (q 0) (q 1)
      (by rw [hidx 2, hinf 0 2 (by decide)]; ring)
      (by rw [hidx 2, hinf 1 2 (by decide)]; ring)
      (hqcop 0 1 (by decide))
  have hCB : (C : Set G) * (B : Set G) = (H 2 : Set G) :=
    mul_eq_of_coprime_index_div inf_le_right inf_le_right (q 1) (q 0)
      (by rw [hidx 2, hinf 1 2 (by decide)]; ring)
      (by rw [hidx 2, hinf 0 2 (by decide)]; ring)
      (hqcop 1 0 (by decide))
  have h01 : (H 0 : Set G) * (H 1 : Set G) = (A : Set G) * (B : Set G) * (C : Set G) := by
    calc (H 0 : Set G) * (H 1 : Set G)
        = ((B : Set G) * (A : Set G)) * ((A : Set G) * (C : Set G)) := by rw [hBA, hAC]
      _ = (B : Set G) * ((A : Set G) * (A : Set G)) * (C : Set G) := by simp only [mul_assoc]
      _ = ((B : Set G) * (A : Set G)) * (C : Set G) := by rw [coe_mul_coe]
      _ = (A : Set G) * (B : Set G) * (C : Set G) := by rw [hBA, ← hAB]
  have h10 : (H 1 : Set G) * (H 0 : Set G) = (A : Set G) * (B : Set G) * (C : Set G) := by
    calc (H 1 : Set G) * (H 0 : Set G)
        = ((C : Set G) * (A : Set G)) * ((A : Set G) * (B : Set G)) := by rw [hCA, hAB]
      _ = (C : Set G) * ((A : Set G) * (A : Set G)) * (B : Set G) := by simp only [mul_assoc]
      _ = ((C : Set G) * (A : Set G)) * (B : Set G) := by rw [coe_mul_coe]
      _ = ((A : Set G) * (C : Set G)) * (B : Set G) := by rw [hCA, ← hAC]
      _ = (A : Set G) * ((C : Set G) * (B : Set G)) := mul_assoc _ _ _
      _ = (A : Set G) * ((B : Set G) * (C : Set G)) := by rw [hCB, ← hBC]
      _ = (A : Set G) * (B : Set G) * (C : Set G) := (mul_assoc _ _ _).symm
  have h02 : (H 0 : Set G) * (H 2 : Set G) = (A : Set G) * (B : Set G) * (C : Set G) := by
    calc (H 0 : Set G) * (H 2 : Set G)
        = ((A : Set G) * (B : Set G)) * ((B : Set G) * (C : Set G)) := by rw [hAB, hBC]
      _ = (A : Set G) * ((B : Set G) * (B : Set G)) * (C : Set G) := by simp only [mul_assoc]
      _ = (A : Set G) * (B : Set G) * (C : Set G) := by rw [coe_mul_coe]
  have h12 : (H 1 : Set G) * (H 2 : Set G) = (A : Set G) * (B : Set G) * (C : Set G) := by
    calc (H 1 : Set G) * (H 2 : Set G)
        = ((A : Set G) * (C : Set G)) * ((C : Set G) * (B : Set G)) := by rw [hAC, hCB]
      _ = (A : Set G) * ((C : Set G) * (C : Set G)) * (B : Set G) := by simp only [mul_assoc]
      _ = (A : Set G) * ((C : Set G) * (B : Set G)) := by rw [coe_mul_coe, mul_assoc]
      _ = (A : Set G) * ((B : Set G) * (C : Set G)) := by rw [hCB, ← hBC]
      _ = (A : Set G) * (B : Set G) * (C : Set G) := (mul_assoc _ _ _).symm
  let M : Subgroup G := H 0 ⊔ H 1
  have hM01 : (M : Set G) = (H 0 : Set G) * (H 1 : Set G) :=
    coe_sup_eq_mul (H 0) (H 1) (h01.trans h10.symm)
  have hM02 : (M : Set G) = (H 0 : Set G) * (H 2 : Set G) := hM01.trans (h01.trans h02.symm)
  have hM12 : (M : Set G) = (H 1 : Set G) * (H 2 : Set G) := hM01.trans (h01.trans h12.symm)
  have hMdisj : Pairwise (fun i j : Fin 3 => Disjoint (a i • (M : Set G)) (a j • (M : Set G))) := by
    intro i j hij
    rcases fin3_eq i with rfl | rfl | rfl <;> rcases fin3_eq j with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact disjoint_coset_of_subset_mul hM01.subset (hdisj hij)
    · exact disjoint_coset_of_subset_mul hM02.subset (hdisj hij)
    · exact (disjoint_coset_of_subset_mul hM01.subset (hdisj hij.symm)).symm
    · exact absurd rfl hij
    · exact disjoint_coset_of_subset_mul hM12.subset (hdisj hij)
    · exact (disjoint_coset_of_subset_mul hM02.subset (hdisj hij.symm)).symm
    · exact (disjoint_coset_of_subset_mul hM12.subset (hdisj hij.symm)).symm
    · exact absurd rfl hij
  have h2M : 2 * Nat.card M = Nat.card G := by
    have h := ncard_mul_mul_indices (H 0) (H 1)
    rw [← hM01, ncard_coe_subgroup M, hidx 0, hidx 1, hinf 0 1 (by decide)] at h
    have hpos : 0 < 2 * q 0 * q 1 := Nat.mul_pos (Nat.mul_pos (by omega) (hqpos 0)) (hqpos 1)
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc 2 * Nat.card M * (2 * q 0 * q 1)
        = Nat.card M * (2 * q 0) * (2 * q 1) := by ring
      _ = Nat.card G * (2 * q 0 * q 1) := h
  have h3M : 3 * Nat.card M ≤ Nat.card G := card_mul_le_of_disjoint_cosets M a hMdisj
  have hMpos : 0 < Nat.card M := Nat.card_pos
  omega

/-! ### Inclusion-exclusion bound for triples in `k = 4` (Zhu, eq. (3.2)) -/

/-- Exact fiberwise cardinality for triples `(x, y, z)` whose cosets `x A, y B, z C` meet at a
common element `w ∈ G`. -/
private theorem card_triple_cover_mul_card_inf {G : Type*} [Group G] (A B C : Subgroup G) :
    ({p : G × G × G | ∃ w : G, w⁻¹ * p.1 ∈ A ∧ w⁻¹ * p.2.1 ∈ B ∧ w⁻¹ * p.2.2 ∈ C}).ncard *
        Nat.card (A ⊓ B ⊓ C : Subgroup G) =
      Nat.card G * Nat.card A * Nat.card B * Nat.card C := by
  let U : Set (G × G × G) :=
    {p | ∃ w : G, w⁻¹ * p.1 ∈ A ∧ w⁻¹ * p.2.1 ∈ B ∧ w⁻¹ * p.2.2 ∈ C}
  change U.ncard * Nat.card (A ⊓ B ⊓ C : Subgroup G) =
    Nat.card G * Nat.card A * Nat.card B * Nat.card C
  rw [← Nat.card_coe_set_eq, ← Nat.card_prod, ← Nat.card_prod, ← Nat.card_prod, ← Nat.card_prod]
  let wit (p : ↥U) : G := Classical.choose p.2
  have hwit (p : ↥U) :
      (wit p)⁻¹ * p.1.1 ∈ A ∧ (wit p)⁻¹ * p.1.2.1 ∈ B ∧ (wit p)⁻¹ * p.1.2.2 ∈ C :=
    Classical.choose_spec p.2
  let mkU (w : G) (a' : A) (b' : B) (c' : C) : ↥U :=
    ⟨(w * (a' : G), w * (b' : G), w * (c' : G)),
      ⟨w,
       by show w⁻¹ * (w * (a' : G)) ∈ A; rw [inv_mul_cancel_left]; exact a'.2,
       by show w⁻¹ * (w * (b' : G)) ∈ B; rw [inv_mul_cancel_left]; exact b'.2,
       by show w⁻¹ * (w * (c' : G)) ∈ C; rw [inv_mul_cancel_left]; exact c'.2⟩⟩
  refine Nat.card_congr
    { toFun := fun ⟨p, t⟩ =>
        (((wit p * (t : G),
           ⟨(t : G)⁻¹ * ((wit p)⁻¹ * p.1.1),
             A.mul_mem (A.inv_mem (Subgroup.mem_inf.mp (Subgroup.mem_inf.mp t.2).1).1)
               (hwit p).1⟩),
          ⟨(t : G)⁻¹ * ((wit p)⁻¹ * p.1.2.1),
            B.mul_mem (B.inv_mem (Subgroup.mem_inf.mp (Subgroup.mem_inf.mp t.2).1).2)
              (hwit p).2.1⟩),
         ⟨(t : G)⁻¹ * ((wit p)⁻¹ * p.1.2.2),
           C.mul_mem (C.inv_mem (Subgroup.mem_inf.mp t.2).2) (hwit p).2.2⟩)
      invFun := fun ⟨⟨⟨w, a'⟩, b'⟩, c'⟩ =>
        let p := mkU w a' b' c'
        have htA : (wit p)⁻¹ * w ∈ A := by
          have h : (wit p)⁻¹ * (w * (a' : G)) * (a' : G)⁻¹ ∈ A :=
            A.mul_mem (hwit p).1 (A.inv_mem a'.2)
          have heq : (wit p)⁻¹ * (w * (a' : G)) * (a' : G)⁻¹ = (wit p)⁻¹ * w := by
            rw [← mul_assoc, mul_inv_cancel_right]
          exact heq ▸ h
        have htB : (wit p)⁻¹ * w ∈ B := by
          have h : (wit p)⁻¹ * (w * (b' : G)) * (b' : G)⁻¹ ∈ B :=
            B.mul_mem (hwit p).2.1 (B.inv_mem b'.2)
          have heq : (wit p)⁻¹ * (w * (b' : G)) * (b' : G)⁻¹ = (wit p)⁻¹ * w := by
            rw [← mul_assoc, mul_inv_cancel_right]
          exact heq ▸ h
        have htC : (wit p)⁻¹ * w ∈ C := by
          have h : (wit p)⁻¹ * (w * (c' : G)) * (c' : G)⁻¹ ∈ C :=
            C.mul_mem (hwit p).2.2 (C.inv_mem c'.2)
          have heq : (wit p)⁻¹ * (w * (c' : G)) * (c' : G)⁻¹ = (wit p)⁻¹ * w := by
            rw [← mul_assoc, mul_inv_cancel_right]
          exact heq ▸ h
        ⟨p, ⟨(wit p)⁻¹ * w, Subgroup.mem_inf.mpr ⟨Subgroup.mem_inf.mpr ⟨htA, htB⟩, htC⟩⟩⟩
      left_inv := fun ⟨p, t⟩ => by
        have hp : mkU (wit p * (t : G))
            ⟨(t : G)⁻¹ * ((wit p)⁻¹ * p.1.1),
              A.mul_mem (A.inv_mem (Subgroup.mem_inf.mp (Subgroup.mem_inf.mp t.2).1).1)
                (hwit p).1⟩
            ⟨(t : G)⁻¹ * ((wit p)⁻¹ * p.1.2.1),
              B.mul_mem (B.inv_mem (Subgroup.mem_inf.mp (Subgroup.mem_inf.mp t.2).1).2)
                (hwit p).2.1⟩
            ⟨(t : G)⁻¹ * ((wit p)⁻¹ * p.1.2.2),
              C.mul_mem (C.inv_mem (Subgroup.mem_inf.mp t.2).2) (hwit p).2.2⟩ = p := by
          apply Subtype.ext
          apply Prod.ext
          · show wit p * (t : G) * ((t : G)⁻¹ * ((wit p)⁻¹ * p.1.1)) = p.1.1
            rw [mul_assoc (wit p), mul_inv_cancel_left, mul_inv_cancel_left]
          · apply Prod.ext
            · show wit p * (t : G) * ((t : G)⁻¹ * ((wit p)⁻¹ * p.1.2.1)) = p.1.2.1
              rw [mul_assoc (wit p), mul_inv_cancel_left, mul_inv_cancel_left]
            · show wit p * (t : G) * ((t : G)⁻¹ * ((wit p)⁻¹ * p.1.2.2)) = p.1.2.2
              rw [mul_assoc (wit p), mul_inv_cancel_left, mul_inv_cancel_left]
        apply Prod.ext
        · exact hp
        · apply Subtype.ext
          exact (congrArg (fun y => (wit y)⁻¹ * (wit p * (t : G))) hp).trans
            (inv_mul_cancel_left (wit p) (t : G))
      right_inv := fun ⟨⟨⟨w, a'⟩, b'⟩, c'⟩ => by
        let p := mkU w a' b' c'
        apply Prod.ext
        · apply Prod.ext
          · apply Prod.ext
            · exact mul_inv_cancel_left (wit p) w
            · apply Subtype.ext
              change ((wit p)⁻¹ * w)⁻¹ * ((wit p)⁻¹ * (w * (a' : G))) = (a' : G)
              rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]
          · apply Subtype.ext
            change ((wit p)⁻¹ * w)⁻¹ * ((wit p)⁻¹ * (w * (b' : G))) = (b' : G)
            rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]
        · apply Subtype.ext
          change ((wit p)⁻¹ * w)⁻¹ * ((wit p)⁻¹ * (w * (c' : G))) = (c' : G)
          rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left] }

private theorem triple_ie_bound {G : Type*} [Group G] [Finite G]
    (A B C : Subgroup G) (a b c : G)
    (hAB : Disjoint (a • (A : Set G)) (b • (B : Set G)))
    (hAC : Disjoint (a • (A : Set G)) (c • (C : Set G)))
    (hBC : Disjoint (b • (B : Set G)) (c • (C : Set G)))
    (qA qB qC rAB rAC rBC rABC : ℕ)
    (hqA : 0 < qA) (hqB : 0 < qB) (hqC : 0 < qC)
    (hiA : A.index = 3 * qA) (hiB : B.index = 3 * qB) (hiC : C.index = 3 * qC)
    (hiAB : (A ⊓ B).index = 3 * qA * qB * rAB)
    (hiAC : (A ⊓ C).index = 3 * qA * qC * rAC)
    (hiBC : (B ⊓ C).index = 3 * qB * qC * rBC)
    (hiABC : (A ⊓ B ⊓ C).index = 3 * qA * qB * qC * rABC) :
    3 * (rAB + rAC + rBC) + rABC < 9 + rAB * rAC + rAB * rBC + rAC * rBC := by
  let n : ℕ := Nat.card G
  have hn : 0 < n := Nat.card_pos
  have hprod (X Y : Subgroup G) (qX qY rXY : ℕ) (hqX : 0 < qX) (hqY : 0 < qY)
      (hiX : X.index = 3 * qX) (hiY : Y.index = 3 * qY)
      (hiXY : (X ⊓ Y).index = 3 * qX * qY * rXY) :
      3 * ((X : Set G) * (Y : Set G)).ncard = rXY * n := by
    have h := ncard_mul_mul_indices X Y
    rw [hiX, hiY, hiXY] at h
    have hpos : 0 < 3 * qX * qY := Nat.mul_pos (Nat.mul_pos (by omega) hqX) hqY
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc 3 * ((X : Set G) * (Y : Set G)).ncard * (3 * qX * qY)
        = ((X : Set G) * (Y : Set G)).ncard * (3 * qX) * (3 * qY) := by ring
      _ = n * (3 * qX * qY * rXY) := h
      _ = rXY * n * (3 * qX * qY) := by ring
  have h3AB : 3 * ((A : Set G) * (B : Set G)).ncard = rAB * n :=
    hprod A B qA qB rAB hqA hqB hiA hiB hiAB
  have h3AC : 3 * ((A : Set G) * (C : Set G)).ncard = rAC * n :=
    hprod A C qA qC rAC hqA hqC hiA hiC hiAC
  have h3BC : 3 * ((B : Set G) * (C : Set G)).ncard = rBC * n :=
    hprod B C qB qC rBC hqB hqC hiB hiC hiBC
  let S₁ : Set (G × G × G) := {p | p.1⁻¹ * p.2.1 ∈ (A : Set G) * (B : Set G)}
  let S₂ : Set (G × G × G) := {p | p.1⁻¹ * p.2.2 ∈ (A : Set G) * (C : Set G)}
  let S₃ : Set (G × G × G) := {p | p.2.1⁻¹ * p.2.2 ∈ (B : Set G) * (C : Set G)}
  have hne : S₁ ∪ S₂ ∪ S₃ ≠ Set.univ := by
    intro heq
    have hmem : (a, b, c) ∈ S₁ ∪ S₂ ∪ S₃ := heq.symm ▸ Set.mem_univ (a, b, c)
    rcases hmem with (h1 | h2) | h3
    · exact notMem_mul_of_disjoint hAB h1
    · exact notMem_mul_of_disjoint hAC h2
    · exact notMem_mul_of_disjoint hBC h3
  have hunion_lt : (S₁ ∪ S₂ ∪ S₃).ncard < n * n * n := by
    have h := Set.ncard_lt_card hne
    rw [Nat.card_prod, Nat.card_prod, ← mul_assoc] at h
    exact h
  have hie : S₁.ncard + S₂.ncard + S₃.ncard + (S₁ ∩ S₂ ∩ S₃).ncard <
      n * n * n + (S₁ ∩ S₂).ncard + (S₁ ∩ S₃).ncard + (S₂ ∩ S₃).ncard := by
    have h1 := Set.ncard_union_add_ncard_inter (S₁ ∪ S₂) S₃ (Set.toFinite _) (Set.toFinite _)
    have h2 := Set.ncard_union_add_ncard_inter S₁ S₂ (Set.toFinite _) (Set.toFinite _)
    have h3 := Set.ncard_union_add_ncard_inter (S₁ ∩ S₃) (S₂ ∩ S₃) (Set.toFinite _) (Set.toFinite _)
    have hu : (S₁ ∪ S₂) ∩ S₃ = (S₁ ∩ S₃) ∪ (S₂ ∩ S₃) := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_union]; tauto
    have hi : (S₁ ∩ S₃) ∩ (S₂ ∩ S₃) = S₁ ∩ S₂ ∩ S₃ := by
      ext p; simp only [Set.mem_inter_iff]; tauto
    rw [hu] at h1
    rw [hi] at h3
    omega
  have hS₁ : S₁.ncard = n * n * ((A : Set G) * (B : Set G)).ncard := by
    dsimp only [n]
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_prod, ← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun ⟨⟨x, y, z⟩, h⟩ => ((x, z), ⟨x⁻¹ * y, h⟩)
        invFun := fun ⟨⟨x, z⟩, ⟨u, hu⟩⟩ =>
          ⟨(x, x * u, z), by
            show x⁻¹ * (x * u) ∈ (A : Set G) * (B : Set G)
            rw [inv_mul_cancel_left]
            exact hu⟩
        left_inv := fun ⟨⟨x, y, z⟩, _⟩ => by
          apply Subtype.ext
          show (x, x * (x⁻¹ * y), z) = (x, y, z)
          rw [mul_inv_cancel_left]
        right_inv := fun ⟨⟨x, z⟩, ⟨u, _⟩⟩ => by
          apply Prod.ext
          · rfl
          · apply Subtype.ext; exact inv_mul_cancel_left x u }
  have hS₂ : S₂.ncard = n * n * ((A : Set G) * (C : Set G)).ncard := by
    dsimp only [n]
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_prod, ← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun ⟨⟨x, y, z⟩, h⟩ => ((x, y), ⟨x⁻¹ * z, h⟩)
        invFun := fun ⟨⟨x, y⟩, ⟨u, hu⟩⟩ =>
          ⟨(x, y, x * u), by
            show x⁻¹ * (x * u) ∈ (A : Set G) * (C : Set G)
            rw [inv_mul_cancel_left]
            exact hu⟩
        left_inv := fun ⟨⟨x, y, z⟩, _⟩ => by
          apply Subtype.ext
          show (x, y, x * (x⁻¹ * z)) = (x, y, z)
          rw [mul_inv_cancel_left]
        right_inv := fun ⟨⟨x, y⟩, ⟨u, _⟩⟩ => by
          apply Prod.ext
          · rfl
          · apply Subtype.ext; exact inv_mul_cancel_left x u }
  have hS₃ : S₃.ncard = n * n * ((B : Set G) * (C : Set G)).ncard := by
    dsimp only [n]
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_prod, ← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun ⟨⟨x, y, z⟩, h⟩ => ((x, y), ⟨y⁻¹ * z, h⟩)
        invFun := fun ⟨⟨x, y⟩, ⟨u, hu⟩⟩ =>
          ⟨(x, y, y * u), by
            show y⁻¹ * (y * u) ∈ (B : Set G) * (C : Set G)
            rw [inv_mul_cancel_left]
            exact hu⟩
        left_inv := fun ⟨⟨x, y, z⟩, _⟩ => by
          apply Subtype.ext
          show (x, y, y * (y⁻¹ * z)) = (x, y, z)
          rw [mul_inv_cancel_left]
        right_inv := fun ⟨⟨x, y⟩, ⟨u, _⟩⟩ => by
          apply Prod.ext
          · rfl
          · apply Subtype.ext; exact inv_mul_cancel_left y u }
  have hS₁₂ : (S₁ ∩ S₂).ncard =
      n * ((A : Set G) * (B : Set G)).ncard * ((A : Set G) * (C : Set G)).ncard := by
    dsimp only [n]
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      ← Nat.card_prod, ← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun ⟨⟨x, y, z⟩, ⟨h1, h2⟩⟩ => ((x, ⟨x⁻¹ * y, h1⟩), ⟨x⁻¹ * z, h2⟩)
        invFun := fun ⟨⟨x, ⟨u, hu⟩⟩, ⟨v, hv⟩⟩ =>
          ⟨(x, x * u, x * v),
            ⟨by show x⁻¹ * (x * u) ∈ (A : Set G) * (B : Set G); rw [inv_mul_cancel_left]; exact hu,
             by show x⁻¹ * (x * v) ∈ (A : Set G) * (C : Set G); rw [inv_mul_cancel_left]; exact hv⟩⟩
        left_inv := fun ⟨⟨x, y, z⟩, ⟨_, _⟩⟩ => by
          apply Subtype.ext
          dsimp only
          rw [mul_inv_cancel_left, mul_inv_cancel_left]
        right_inv := fun ⟨⟨x, ⟨u, _⟩⟩, ⟨v, _⟩⟩ => by
          apply Prod.ext
          · apply Prod.ext
            · rfl
            · apply Subtype.ext; dsimp only; exact inv_mul_cancel_left x u
          · apply Subtype.ext; dsimp only; exact inv_mul_cancel_left x v }
  have hS₁₃ : (S₁ ∩ S₃).ncard =
      n * ((A : Set G) * (B : Set G)).ncard * ((B : Set G) * (C : Set G)).ncard := by
    dsimp only [n]
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      ← Nat.card_prod, ← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun ⟨⟨x, y, z⟩, ⟨h1, h2⟩⟩ => ((y, ⟨x⁻¹ * y, h1⟩), ⟨y⁻¹ * z, h2⟩)
        invFun := fun ⟨⟨y, ⟨u, hu⟩⟩, ⟨v, hv⟩⟩ =>
          ⟨(y * u⁻¹, y, y * v),
            ⟨by
               show (y * u⁻¹)⁻¹ * y ∈ (A : Set G) * (B : Set G)
               rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
               exact hu,
             by show y⁻¹ * (y * v) ∈ (B : Set G) * (C : Set G); rw [inv_mul_cancel_left]; exact hv⟩⟩
        left_inv := fun ⟨⟨x, y, z⟩, ⟨_, _⟩⟩ => by
          apply Subtype.ext
          dsimp only
          rw [mul_inv_rev, inv_inv, mul_inv_cancel_left, mul_inv_cancel_left]
        right_inv := fun ⟨⟨y, ⟨u, _⟩⟩, ⟨v, _⟩⟩ => by
          apply Prod.ext
          · apply Prod.ext
            · rfl
            · apply Subtype.ext
              dsimp only
              rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
          · apply Subtype.ext; dsimp only; exact inv_mul_cancel_left y v }
  have hS₂₃ : (S₂ ∩ S₃).ncard =
      n * ((A : Set G) * (C : Set G)).ncard * ((B : Set G) * (C : Set G)).ncard := by
    dsimp only [n]
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
      ← Nat.card_prod, ← Nat.card_prod]
    exact Nat.card_congr
      { toFun := fun ⟨⟨x, y, z⟩, ⟨h1, h2⟩⟩ => ((z, ⟨x⁻¹ * z, h1⟩), ⟨y⁻¹ * z, h2⟩)
        invFun := fun ⟨⟨z, ⟨u, hu⟩⟩, ⟨v, hv⟩⟩ =>
          ⟨(z * u⁻¹, z * v⁻¹, z),
            ⟨by
               show (z * u⁻¹)⁻¹ * z ∈ (A : Set G) * (C : Set G)
               rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
               exact hu,
             by
               show (z * v⁻¹)⁻¹ * z ∈ (B : Set G) * (C : Set G)
               rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
               exact hv⟩⟩
        left_inv := fun ⟨⟨x, y, z⟩, ⟨_, _⟩⟩ => by
          apply Subtype.ext
          dsimp only
          rw [mul_inv_rev, inv_inv, mul_inv_cancel_left, mul_inv_rev, inv_inv, mul_inv_cancel_left]
        right_inv := fun ⟨⟨z, ⟨u, _⟩⟩, ⟨v, _⟩⟩ => by
          apply Prod.ext
          · apply Prod.ext
            · rfl
            · apply Subtype.ext
              dsimp only
              rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
          · apply Subtype.ext
            dsimp only
            rw [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one] }
  let U : Set (G × G × G) :=
    {p | ∃ w : G, w⁻¹ * p.1 ∈ A ∧ w⁻¹ * p.2.1 ∈ B ∧ w⁻¹ * p.2.2 ∈ C}
  have hUsub : U ⊆ S₁ ∩ S₂ ∩ S₃ := by
    rintro ⟨x, y, z⟩ ⟨w, hwA, hwB, hwC⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · show x⁻¹ * y ∈ (A : Set G) * (B : Set G)
      have h1 : (w⁻¹ * x)⁻¹ * (w⁻¹ * y) = x⁻¹ * y := by
        rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
      rw [← h1]
      exact Set.mul_mem_mul (A.inv_mem hwA) hwB
    · show x⁻¹ * z ∈ (A : Set G) * (C : Set G)
      have h2 : (w⁻¹ * x)⁻¹ * (w⁻¹ * z) = x⁻¹ * z := by
        rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
      rw [← h2]
      exact Set.mul_mem_mul (A.inv_mem hwA) hwC
    · show y⁻¹ * z ∈ (B : Set G) * (C : Set G)
      have h3 : (w⁻¹ * y)⁻¹ * (w⁻¹ * z) = y⁻¹ * z := by
        rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left]
      rw [← h3]
      exact Set.mul_mem_mul (B.inv_mem hwB) hwC
  have hUcard : U.ncard * Nat.card (A ⊓ B ⊓ C : Subgroup G) =
      n * Nat.card A * Nat.card B * Nat.card C := card_triple_cover_mul_card_inf A B C
  have hAcard : 3 * qA * Nat.card A = n := hiA ▸ A.index_mul_card
  have hBcard : 3 * qB * Nat.card B = n := hiB ▸ B.index_mul_card
  have hCcard : 3 * qC * Nat.card C = n := hiC ▸ C.index_mul_card
  have hABCcard : 3 * qA * qB * qC * rABC * Nat.card (A ⊓ B ⊓ C : Subgroup G) = n :=
    hiABC ▸ (A ⊓ B ⊓ C).index_mul_card
  have hn3 : n * n * n = (3 * qA * Nat.card A) * (3 * qB * Nat.card B) * (3 * qC * Nat.card C) := by
    rw [hAcard, hBcard, hCcard]
  have hU9 : rABC * (n * n * n) = 9 * U.ncard := by
    apply Nat.eq_of_mul_eq_mul_right hn
    calc rABC * (n * n * n) * n
        = rABC * ((3 * qA * Nat.card A) * (3 * qB * Nat.card B) * (3 * qC * Nat.card C)) * n := by
          rw [hn3]
      _ = 9 * (3 * qA * qB * qC * rABC) * (n * Nat.card A * Nat.card B * Nat.card C) := by ring
      _ = 9 * (3 * qA * qB * qC * rABC) * (U.ncard * Nat.card (A ⊓ B ⊓ C : Subgroup G)) := by
          rw [← hUcard]
      _ = 9 * U.ncard * (3 * qA * qB * qC * rABC * Nat.card (A ⊓ B ⊓ C : Subgroup G)) := by ring
      _ = 9 * U.ncard * n := by rw [hABCcard]
  have hS₁₂₃ : rABC * (n * n * n) ≤ 9 * (S₁ ∩ S₂ ∩ S₃).ncard :=
    hU9.symm ▸ Nat.mul_le_mul_left 9 (Set.ncard_le_ncard hUsub (Set.toFinite _))
  have h9S₁ : 9 * S₁.ncard = 3 * rAB * (n * n * n) := by
    calc 9 * S₁.ncard = 3 * (n * n) * (3 * ((A : Set G) * (B : Set G)).ncard) := by rw [hS₁]; ring
      _ = 3 * (n * n) * (rAB * n) := by rw [h3AB]
      _ = 3 * rAB * (n * n * n) := by ring
  have h9S₂ : 9 * S₂.ncard = 3 * rAC * (n * n * n) := by
    calc 9 * S₂.ncard = 3 * (n * n) * (3 * ((A : Set G) * (C : Set G)).ncard) := by rw [hS₂]; ring
      _ = 3 * (n * n) * (rAC * n) := by rw [h3AC]
      _ = 3 * rAC * (n * n * n) := by ring
  have h9S₃ : 9 * S₃.ncard = 3 * rBC * (n * n * n) := by
    calc 9 * S₃.ncard = 3 * (n * n) * (3 * ((B : Set G) * (C : Set G)).ncard) := by rw [hS₃]; ring
      _ = 3 * (n * n) * (rBC * n) := by rw [h3BC]
      _ = 3 * rBC * (n * n * n) := by ring
  have h9S₁₂ : 9 * (S₁ ∩ S₂).ncard = rAB * rAC * (n * n * n) := by
    calc 9 * (S₁ ∩ S₂).ncard
        = n * (3 * ((A : Set G) * (B : Set G)).ncard) * (3 * ((A : Set G) * (C : Set G)).ncard) := by
          rw [hS₁₂]; ring
      _ = n * (rAB * n) * (rAC * n) := by rw [h3AB, h3AC]
      _ = rAB * rAC * (n * n * n) := by ring
  have h9S₁₃ : 9 * (S₁ ∩ S₃).ncard = rAB * rBC * (n * n * n) := by
    calc 9 * (S₁ ∩ S₃).ncard
        = n * (3 * ((A : Set G) * (B : Set G)).ncard) * (3 * ((B : Set G) * (C : Set G)).ncard) := by
          rw [hS₁₃]; ring
      _ = n * (rAB * n) * (rBC * n) := by rw [h3AB, h3BC]
      _ = rAB * rBC * (n * n * n) := by ring
  have h9S₂₃ : 9 * (S₂ ∩ S₃).ncard = rAC * rBC * (n * n * n) := by
    calc 9 * (S₂ ∩ S₃).ncard
        = n * (3 * ((A : Set G) * (C : Set G)).ncard) * (3 * ((B : Set G) * (C : Set G)).ncard) := by
          rw [hS₂₃]; ring
      _ = n * (rAC * n) * (rBC * n) := by rw [h3AC, h3BC]
      _ = rAC * rBC * (n * n * n) := by ring
  have h9 : 9 * S₁.ncard + 9 * S₂.ncard + 9 * S₃.ncard + 9 * (S₁ ∩ S₂ ∩ S₃).ncard <
      9 * (n * n * n) + 9 * (S₁ ∩ S₂).ncard + 9 * (S₁ ∩ S₃).ncard + 9 * (S₂ ∩ S₃).ncard := by
    omega
  rw [h9S₁, h9S₂, h9S₃, h9S₁₂, h9S₁₃, h9S₂₃] at h9
  have hlt9 : (3 * (rAB + rAC + rBC) + rABC) * (n * n * n) <
      (9 + rAB * rAC + rAB * rBC + rAC * rBC) * (n * n * n) := by
    calc (3 * (rAB + rAC + rBC) + rABC) * (n * n * n)
        = 3 * rAB * (n * n * n) + 3 * rAC * (n * n * n) + 3 * rBC * (n * n * n) +
            rABC * (n * n * n) := by ring
      _ ≤ 3 * rAB * (n * n * n) + 3 * rAC * (n * n * n) + 3 * rBC * (n * n * n) +
            9 * (S₁ ∩ S₂ ∩ S₃).ncard := Nat.add_le_add_left hS₁₂₃ _
      _ < 9 * (n * n * n) + rAB * rAC * (n * n * n) + rAB * rBC * (n * n * n) +
            rAC * rBC * (n * n * n) := h9
      _ = (9 + rAB * rAC + rAB * rBC + rAC * rBC) * (n * n * n) := by ring
  exact Nat.lt_of_mul_lt_mul_right hlt9

/-! ### The case `k = 4` (Zhu, Theorem 3.1) -/

private theorem gcd_eq_three_of_four {G : Type*} [Group G] [Finite G]
    (H : Fin 4 → Subgroup G) (a : Fin 4 → G)
    (hdisj : Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))))
    (hlt : ∀ i j : Fin 4, i ≠ j → Nat.gcd (H i).index (H j).index < 4) :
    ∀ i j : Fin 4, i ≠ j → Nat.gcd (H i).index (H j).index = 3 := by
  have h23 : ∀ i j : Fin 4, i ≠ j →
      Nat.gcd (H i).index (H j).index = 2 ∨ Nat.gcd (H i).index (H j).index = 3 := by
    intro i j hij
    have h2 := two_le_gcd_of_disjoint (hdisj hij)
    have h4 := hlt i j hij
    omega
  have hpair : ∀ x y z : Fin 4, x ≠ y → x ≠ z → y ≠ z →
      Nat.gcd (H x).index (H y).index = Nat.gcd (H x).index (H z).index →
      Nat.gcd (H y).index (H z).index = Nat.gcd (H x).index (H y).index := by
    intro x y z hxy hxz hyz heq
    have hdvd : Nat.gcd (H x).index (H y).index ∣ Nat.gcd (H y).index (H z).index :=
      Nat.dvd_gcd (Nat.gcd_dvd_right (H x).index (H y).index)
        (heq.symm ▸ Nat.gcd_dvd_right (H x).index (H z).index)
    rcases h23 x y hxy with h1 | h1 <;> rcases h23 y z hyz with h2 | h2
    · omega
    · rw [h1, h2] at hdvd; omega
    · rw [h1, h2] at hdvd; omega
    · omega
  have hex_third : ∀ i j : Fin 4, i ≠ j → ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by decide
  intro i j hij
  obtain ⟨k, hki, hkj⟩ := hex_third i j hij
  let f : Fin 3 → Fin 4 := fun t => match t.val with
    | 0 => i
    | 1 => j
    | _ => k
  have hf0 : f 0 = i := rfl
  have hf1 : f 1 = j := rfl
  have hf2 : f 2 = k := rfl
  have hfinj : Function.Injective f := by
    intro x y hxy
    rcases fin3_eq x with rfl | rfl | rfl <;> rcases fin3_eq y with rfl | rfl | rfl <;>
      simp only [hf0, hf1, hf2] at hxy
    · rfl
    · exact absurd hxy hij
    · exact absurd hxy hki.symm
    · exact absurd hxy hij.symm
    · rfl
    · exact absurd hxy hkj.symm
    · exact absurd hxy hki
    · exact absurd hxy hkj
    · rfl
  obtain ⟨u, v, huv, hge3⟩ := sun_three (fun t => H (f t)) (fun t => a (f t))
    (fun _ _ hne => hdisj (hfinj.ne hne))
  have hone3 : Nat.gcd (H i).index (H j).index = 3 ∨
      Nat.gcd (H i).index (H k).index = 3 ∨
      Nat.gcd (H j).index (H k).index = 3 := by
    rcases fin3_eq u with rfl | rfl | rfl <;> rcases fin3_eq v with rfl | rfl | rfl <;>
      simp only [hf0, hf1, hf2] at hge3
    · exact absurd huv (by decide)
    · have := hlt i j hij; left; omega
    · have := hlt i k hki.symm; right; left; omega
    · exact absurd huv (by decide)
    · exact absurd huv (by decide)
    · have := hlt j k hkj.symm; right; right; omega
    · exact absurd huv (by decide)
    · exact absurd huv (by decide)
    · exact absurd huv (by decide)
  rcases h23 i j hij with h1 | h1 <;>
    rcases h23 i k hki.symm with h2 | h2 <;>
    rcases h23 j k hkj.symm with h3 | h3
  · rcases hone3 with h | h | h <;> omega
  · have := hpair i j k hij hki.symm hkj.symm (by omega); omega
  · have := hpair j i k hij.symm hkj.symm hki.symm
      (by rw [Nat.gcd_comm (H j).index (H i).index]; omega)
    rw [Nat.gcd_comm (H j).index (H i).index] at this; omega
  · have := hpair k i j hki hkj hij
      (by rw [Nat.gcd_comm (H k).index (H i).index, Nat.gcd_comm (H k).index (H j).index]; omega)
    rw [Nat.gcd_comm (H k).index (H i).index] at this; omega
  · exact h1
  · exact h1
  · exact h1
  · exact h1

private theorem sun_four_case1 {G : Type*} [Group G] [Finite G]
    (H : Fin 4 → Subgroup G) (a : Fin 4 → G)
    (hdisj : Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))))
    (q : Fin 4 → ℕ) (r2 : Fin 4 → Fin 4 → ℕ)
    (hqpos : ∀ i, 0 < q i)
    (hqcop : ∀ i j, i ≠ j → Nat.Coprime (q i) (q j))
    (hqodd : ∀ i : Fin 4, i ≠ 3 → ¬ (2 ∣ q i))
    (hidx : ∀ i, (H i).index = 3 * q i)
    (hidx2 : ∀ i j, i ≠ j → (H i ⊓ H j).index = 3 * q i * q j * r2 i j)
    (hr2_val : ∀ i j, i ≠ j → r2 i j = 1 ∨ r2 i j = 2)
    (hr2_comm : ∀ i j, i ≠ j → r2 i j = r2 j i)
    (h01_1 : r2 0 1 = 1) (h02_1 : r2 0 2 = 1) (h12_1 : r2 1 2 = 1) : False := by
  let A : Subgroup G := H 0 ⊓ H 1
  let B : Subgroup G := H 0 ⊓ H 2
  let C : Subgroup G := H 1 ⊓ H 2
  have hAB : (A : Set G) * (B : Set G) = (H 0 : Set G) :=
    mul_eq_of_coprime_index_div inf_le_left inf_le_left (q 1) (q 2)
      (by rw [hidx 0, hidx2 0 1 (by decide), h01_1, mul_one])
      (by rw [hidx 0, hidx2 0 2 (by decide), h02_1, mul_one])
      (hqcop 1 2 (by decide))
  have hBA : (B : Set G) * (A : Set G) = (H 0 : Set G) :=
    mul_eq_of_coprime_index_div inf_le_left inf_le_left (q 2) (q 1)
      (by rw [hidx 0, hidx2 0 2 (by decide), h02_1, mul_one])
      (by rw [hidx 0, hidx2 0 1 (by decide), h01_1, mul_one])
      (hqcop 2 1 (by decide))
  have hAC : (A : Set G) * (C : Set G) = (H 1 : Set G) :=
    mul_eq_of_coprime_index_div inf_le_right inf_le_left (q 0) (q 2)
      (by rw [hidx 1, hidx2 0 1 (by decide), h01_1, mul_one]; ring)
      (by rw [hidx 1, hidx2 1 2 (by decide), h12_1, mul_one])
      (hqcop 0 2 (by decide))
  have hCA : (C : Set G) * (A : Set G) = (H 1 : Set G) :=
    mul_eq_of_coprime_index_div inf_le_left inf_le_right (q 2) (q 0)
      (by rw [hidx 1, hidx2 1 2 (by decide), h12_1, mul_one])
      (by rw [hidx 1, hidx2 0 1 (by decide), h01_1, mul_one]; ring)
      (hqcop 2 0 (by decide))
  have hBC : (B : Set G) * (C : Set G) = (H 2 : Set G) :=
    mul_eq_of_coprime_index_div inf_le_right inf_le_right (q 0) (q 1)
      (by rw [hidx 2, hidx2 0 2 (by decide), h02_1, mul_one]; ring)
      (by rw [hidx 2, hidx2 1 2 (by decide), h12_1, mul_one]; ring)
      (hqcop 0 1 (by decide))
  have hCB : (C : Set G) * (B : Set G) = (H 2 : Set G) :=
    mul_eq_of_coprime_index_div inf_le_right inf_le_right (q 1) (q 0)
      (by rw [hidx 2, hidx2 1 2 (by decide), h12_1, mul_one]; ring)
      (by rw [hidx 2, hidx2 0 2 (by decide), h02_1, mul_one]; ring)
      (hqcop 1 0 (by decide))
  have h01 : (H 0 : Set G) * (H 1 : Set G) = (A : Set G) * (B : Set G) * (C : Set G) := by
    calc (H 0 : Set G) * (H 1 : Set G)
        = ((B : Set G) * (A : Set G)) * ((A : Set G) * (C : Set G)) := by rw [hBA, hAC]
      _ = (B : Set G) * ((A : Set G) * (A : Set G)) * (C : Set G) := by simp only [mul_assoc]
      _ = ((B : Set G) * (A : Set G)) * (C : Set G) := by rw [coe_mul_coe]
      _ = (A : Set G) * (B : Set G) * (C : Set G) := by rw [hBA, ← hAB]
  have h10 : (H 1 : Set G) * (H 0 : Set G) = (A : Set G) * (B : Set G) * (C : Set G) := by
    calc (H 1 : Set G) * (H 0 : Set G)
        = ((C : Set G) * (A : Set G)) * ((A : Set G) * (B : Set G)) := by rw [hCA, hAB]
      _ = (C : Set G) * ((A : Set G) * (A : Set G)) * (B : Set G) := by simp only [mul_assoc]
      _ = ((C : Set G) * (A : Set G)) * (B : Set G) := by rw [coe_mul_coe]
      _ = ((A : Set G) * (C : Set G)) * (B : Set G) := by rw [hCA, ← hAC]
      _ = (A : Set G) * ((C : Set G) * (B : Set G)) := mul_assoc _ _ _
      _ = (A : Set G) * ((B : Set G) * (C : Set G)) := by rw [hCB, ← hBC]
      _ = (A : Set G) * (B : Set G) * (C : Set G) := (mul_assoc _ _ _).symm
  have h02 : (H 0 : Set G) * (H 2 : Set G) = (A : Set G) * (B : Set G) * (C : Set G) := by
    calc (H 0 : Set G) * (H 2 : Set G)
        = ((A : Set G) * (B : Set G)) * ((B : Set G) * (C : Set G)) := by rw [hAB, hBC]
      _ = (A : Set G) * ((B : Set G) * (B : Set G)) * (C : Set G) := by simp only [mul_assoc]
      _ = (A : Set G) * (B : Set G) * (C : Set G) := by rw [coe_mul_coe]
  have h12 : (H 1 : Set G) * (H 2 : Set G) = (A : Set G) * (B : Set G) * (C : Set G) := by
    calc (H 1 : Set G) * (H 2 : Set G)
        = ((A : Set G) * (C : Set G)) * ((C : Set G) * (B : Set G)) := by rw [hAC, hCB]
      _ = (A : Set G) * ((C : Set G) * (C : Set G)) * (B : Set G) := by simp only [mul_assoc]
      _ = (A : Set G) * ((C : Set G) * (B : Set G)) := by rw [coe_mul_coe, mul_assoc]
      _ = (A : Set G) * ((B : Set G) * (C : Set G)) := by rw [hCB, ← hBC]
      _ = (A : Set G) * (B : Set G) * (C : Set G) := (mul_assoc _ _ _).symm
  let M : Subgroup G := H 0 ⊔ H 1
  have hM01 : (M : Set G) = (H 0 : Set G) * (H 1 : Set G) :=
    coe_sup_eq_mul (H 0) (H 1) (h01.trans h10.symm)
  have hM10 : (M : Set G) = (H 1 : Set G) * (H 0 : Set G) := hM01.trans (h01.trans h10.symm)
  have hM02 : (M : Set G) = (H 0 : Set G) * (H 2 : Set G) := hM01.trans (h01.trans h02.symm)
  have hM12 : (M : Set G) = (H 1 : Set G) * (H 2 : Set G) := hM01.trans (h01.trans h12.symm)
  have hdecomp : ∀ j i : Fin 4, j ≠ i → j ≠ 3 → i ≠ 3 →
      ((H j ⊓ H 3 : Subgroup G) : Set G) * ((H j ⊓ H i : Subgroup G) : Set G) = (H j : Set G) := by
    intro j i hji hj3 hi3
    have hrji : r2 j i = 1 := by
      rcases fin4_ne3_eq hj3 with rfl | rfl | rfl <;> rcases fin4_ne3_eq hi3 with rfl | rfl | rfl
      · exact absurd rfl hji
      · exact h01_1
      · exact h02_1
      · exact (hr2_comm 1 0 hji).trans h01_1
      · exact absurd rfl hji
      · exact h12_1
      · exact (hr2_comm 2 0 hji).trans h02_1
      · exact (hr2_comm 2 1 hji).trans h12_1
      · exact absurd rfl hji
    have hcop_r : Nat.Coprime (r2 j 3) (q i) := by
      rcases hr2_val j 3 hj3 with h1 | h2
      · rw [h1]; exact Nat.coprime_one_left (q i)
      · rw [h2]; exact coprime_two_left_of_not_dvd (hqodd i hi3)
    exact mul_eq_of_coprime_index_div inf_le_left inf_le_left (q 3 * r2 j 3) (q i)
      (by rw [hidx j, hidx2 j 3 hj3]; ring)
      (by rw [hidx j, hidx2 j i hji, hrji, mul_one])
      ((hqcop 3 i hi3.symm).mul_left hcop_r)
  have hM3_sub : ∀ i j : Fin 4, j ≠ i → j ≠ 3 → i ≠ 3 →
      (M : Set G) = (H j : Set G) * (H i : Set G) →
      (M : Set G) ⊆ (H 3 : Set G) * (H i : Set G) := by
    intro i j hji hj3 hi3 hMji
    calc (M : Set G)
        = (H j : Set G) * (H i : Set G) := hMji
      _ = ((H j ⊓ H 3 : Subgroup G) : Set G) * ((H j ⊓ H i : Subgroup G) : Set G) *
            (H i : Set G) := by rw [hdecomp j i hji hj3 hi3]
      _ = ((H j ⊓ H 3 : Subgroup G) : Set G) *
            (((H j ⊓ H i : Subgroup G) : Set G) * (H i : Set G)) := mul_assoc _ _ _
      _ ⊆ (H 3 : Set G) * ((H i : Set G) * (H i : Set G)) :=
          Set.mul_subset_mul (fun _ hx => (Subgroup.mem_inf.mp hx).2)
            (Set.mul_subset_mul_right fun _ hx => (Subgroup.mem_inf.mp hx).2)
      _ = (H 3 : Set G) * (H i : Set G) := by rw [coe_mul_coe]
  have hM30 : (M : Set G) ⊆ (H 3 : Set G) * (H 0 : Set G) :=
    hM3_sub 0 1 (by decide) (by decide) (by decide) hM10
  have hM31 : (M : Set G) ⊆ (H 3 : Set G) * (H 1 : Set G) :=
    hM3_sub 1 0 (by decide) (by decide) (by decide) hM01
  have hM32 : (M : Set G) ⊆ (H 3 : Set G) * (H 2 : Set G) :=
    hM3_sub 2 0 (by decide) (by decide) (by decide) hM02
  have hMdisj : Pairwise (fun i j : Fin 4 => Disjoint (a i • (M : Set G)) (a j • (M : Set G))) := by
    intro i j hij
    rcases fin4_eq i with rfl | rfl | rfl | rfl <;> rcases fin4_eq j with rfl | rfl | rfl | rfl
    · exact absurd rfl hij
    · exact disjoint_coset_of_subset_mul hM01.subset (hdisj hij)
    · exact disjoint_coset_of_subset_mul hM02.subset (hdisj hij)
    · exact (disjoint_coset_of_subset_mul hM30 (hdisj hij.symm)).symm
    · exact (disjoint_coset_of_subset_mul hM01.subset (hdisj hij.symm)).symm
    · exact absurd rfl hij
    · exact disjoint_coset_of_subset_mul hM12.subset (hdisj hij)
    · exact (disjoint_coset_of_subset_mul hM31 (hdisj hij.symm)).symm
    · exact (disjoint_coset_of_subset_mul hM02.subset (hdisj hij.symm)).symm
    · exact (disjoint_coset_of_subset_mul hM12.subset (hdisj hij.symm)).symm
    · exact absurd rfl hij
    · exact (disjoint_coset_of_subset_mul hM32 (hdisj hij.symm)).symm
    · exact disjoint_coset_of_subset_mul hM30 (hdisj hij)
    · exact disjoint_coset_of_subset_mul hM31 (hdisj hij)
    · exact disjoint_coset_of_subset_mul hM32 (hdisj hij)
    · exact absurd rfl hij
  have h3M : 3 * Nat.card M = Nat.card G := by
    have h := ncard_mul_mul_indices (H 0) (H 1)
    rw [← hM01, ncard_coe_subgroup M, hidx 0, hidx 1, hidx2 0 1 (by decide), h01_1, mul_one] at h
    have hpos : 0 < 3 * q 0 * q 1 := Nat.mul_pos (Nat.mul_pos (by omega) (hqpos 0)) (hqpos 1)
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc 3 * Nat.card M * (3 * q 0 * q 1)
        = Nat.card M * (3 * q 0) * (3 * q 1) := by ring
      _ = Nat.card G * (3 * q 0 * q 1) := h
  have h4M : 4 * Nat.card M ≤ Nat.card G := card_mul_le_of_disjoint_cosets M a hMdisj
  have hMpos : 0 < Nat.card M := Nat.card_pos
  omega

/-- First half of Case 2: deduce that every pairwise intersection `H_i ∩ H_j` factors as the product
of the two complementary triple intersections `(H_i ∩ H_j ∩ H_k)(H_i ∩ H_j ∩ H_l)`. -/
private theorem sun_four_case2_triple_mul {G : Type*} [Group G] [Finite G]
    (H : Fin 4 → Subgroup G)
    (q : Fin 4 → ℕ) (r2 : Fin 4 → Fin 4 → ℕ) (r3 : Fin 4 → Fin 4 → Fin 4 → ℕ)
    (hqpos : ∀ i, 0 < q i)
    (hqcop : ∀ i j, i ≠ j → Nat.Coprime (q i) (q j))
    (hidx2 : ∀ i j, i ≠ j → (H i ⊓ H j).index = 3 * q i * q j * r2 i j)
    (hidx3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      (H i ⊓ H j ⊓ H k).index = 3 * q i * q j * q k * r3 i j k)
    (hr2_val : ∀ i j, i ≠ j → r2 i j = 1 ∨ r2 i j = 2)
    (hr2_comm : ∀ i j, i ≠ j → r2 i j = r2 j i)
    (hr3_pos : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → 0 < r3 i j k)
    (hr3_ie : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
      3 * (r2 i j + r2 i k + r2 j k) + r3 i j k <
        9 + r2 i j * r2 i k + r2 i j * r2 j k + r2 i k * r2 j k)
    (hr2_dvd_r3 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → k ≠ 3 → r2 i j ∣ r3 i j k)
    (hr3_swap12 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → r3 j i k = r3 i j k)
    (hr3_swap23 : ∀ i j k, i ≠ j → i ≠ k → j ≠ k → r3 i k j = r3 i j k)
    (h01_2 : r2 0 1 = 2) (h02_2 : r2 0 2 = 2) (h12_2 : r2 1 2 = 2) (h012_2 : r3 0 1 2 = 2) :
    ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ((H i ⊓ H j ⊓ H k : Subgroup G) : Set G) * ((H i ⊓ H j ⊓ H l : Subgroup G) : Set G) =
        ((H i ⊓ H j : Subgroup G) : Set G) := by
  have hr2_012 : ∀ i j : Fin 4, i ≠ j → i ≠ 3 → j ≠ 3 → r2 i j = 2 := by
    intro i j hij hi3 hj3
    rcases fin4_ne3_eq hi3 with rfl | rfl | rfl <;> rcases fin4_ne3_eq hj3 with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact h01_2
    · exact h02_2
    · exact (hr2_comm 1 0 hij).trans h01_2
    · exact absurd rfl hij
    · exact h12_2
    · exact (hr2_comm 2 0 hij).trans h02_2
    · exact (hr2_comm 2 1 hij).trans h12_2
    · exact absurd rfl hij
  have hpair3 : ∀ i j : Fin 4, i ≠ j → i ≠ 3 → j ≠ 3 →
      r2 i 3 = r2 j 3 ∧ r3 i j 3 = r2 i 3 := by
    intro i j hij hi3 hj3
    have h2ij : r2 i j = 2 := hr2_012 i j hij hi3 hj3
    have hie := hr3_ie i j 3 hij hi3 hj3
    rw [h2ij] at hie
    have hpos := hr3_pos i j 3 hij hi3 hj3
    have hd1 : r2 i 3 ∣ r3 i j 3 := by
      rw [← hr3_swap23 i j 3 hij hi3 hj3]
      exact hr2_dvd_r3 i 3 j hi3 hij hj3.symm hj3
    have hd2 : r2 j 3 ∣ r3 i j 3 := by
      have hswap : r3 j 3 i = r3 i j 3 :=
        (hr3_swap23 j i 3 hij.symm hj3 hi3).trans (hr3_swap12 i j 3 hij hi3 hj3)
      rw [← hswap]
      exact hr2_dvd_r3 j 3 i hj3 hij.symm hi3.symm hi3
    rcases hr2_val i 3 hi3 with hi1 | hi2 <;> rcases hr2_val j 3 hj3 with hj1 | hj2
    · rw [hi1, hj1] at hie ⊢; omega
    · rw [hi1, hj2] at hie; rw [hj2] at hd2; omega
    · rw [hi2, hj1] at hie; rw [hi2] at hd1; omega
    · rw [hi2, hj2] at hie ⊢; rw [hi2] at hd1; omega
  let c : ℕ := r2 0 3
  have hc_val : c = 1 ∨ c = 2 := hr2_val 0 3 (by decide)
  have h01_3 := hpair3 0 1 (by decide) (by decide) (by decide)
  have h02_3 := hpair3 0 2 (by decide) (by decide) (by decide)
  have h12_3 := hpair3 1 2 (by decide) (by decide) (by decide)
  have hr2_3 : ∀ i : Fin 4, i ≠ 3 → r2 i 3 = c := by
    intro i hi3
    rcases fin4_ne3_eq hi3 with rfl | rfl | rfl
    · rfl
    · exact h01_3.1.symm
    · exact h02_3.1.symm
  have hr3_012 : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      i ≠ 3 → j ≠ 3 → k ≠ 3 → r3 i j k = 2 := by
    intro i j k hij hik hjk hi3 hj3 hk3
    rcases fin4_ne3_eq hi3 with rfl | rfl | rfl
    · rcases fin4_ne3_eq hj3 with rfl | rfl | rfl
      · exact absurd rfl hij
      · rcases fin4_ne3_eq hk3 with rfl | rfl | rfl
        · exact absurd rfl hik
        · exact absurd rfl hjk
        · exact h012_2
      · rcases fin4_ne3_eq hk3 with rfl | rfl | rfl
        · exact absurd rfl hik
        · exact (hr3_swap23 0 1 2 (by decide) (by decide) (by decide)).trans h012_2
        · exact absurd rfl hjk
    · rcases fin4_ne3_eq hj3 with rfl | rfl | rfl
      · rcases fin4_ne3_eq hk3 with rfl | rfl | rfl
        · exact absurd rfl hjk
        · exact absurd rfl hik
        · exact (hr3_swap12 0 1 2 (by decide) (by decide) (by decide)).trans h012_2
      · exact absurd rfl hij
      · rcases fin4_ne3_eq hk3 with rfl | rfl | rfl
        · exact ((hr3_swap23 1 0 2 (by decide) (by decide) (by decide)).trans
            (hr3_swap12 0 1 2 (by decide) (by decide) (by decide))).trans h012_2
        · exact absurd rfl hik
        · exact absurd rfl hjk
    · rcases fin4_ne3_eq hj3 with rfl | rfl | rfl
      · rcases fin4_ne3_eq hk3 with rfl | rfl | rfl
        · exact absurd rfl hjk
        · exact ((hr3_swap12 0 2 1 (by decide) (by decide) (by decide)).trans
            (hr3_swap23 0 1 2 (by decide) (by decide) (by decide))).trans h012_2
        · exact absurd rfl hik
      · rcases fin4_ne3_eq hk3 with rfl | rfl | rfl
        · exact ((hr3_swap12 1 2 0 (by decide) (by decide) (by decide)).trans
            ((hr3_swap23 1 0 2 (by decide) (by decide) (by decide)).trans
              (hr3_swap12 0 1 2 (by decide) (by decide) (by decide)))).trans h012_2
        · exact absurd rfl hjk
        · exact absurd rfl hik
      · exact absurd rfl hij
  have hr3_with3 : ∀ i j : Fin 4, i ≠ j → i ≠ 3 → j ≠ 3 → r3 i j 3 = c := by
    intro i j hij hi3 hj3
    rcases fin4_ne3_eq hi3 with rfl | rfl | rfl <;> rcases fin4_ne3_eq hj3 with rfl | rfl | rfl
    · exact absurd rfl hij
    · exact h01_3.2
    · exact h02_3.2
    · exact (hr3_swap12 0 1 3 (by decide) (by decide) (by decide)).trans h01_3.2
    · exact absurd rfl hij
    · exact h12_3.2.trans h01_3.1.symm
    · exact (hr3_swap12 0 2 3 (by decide) (by decide) (by decide)).trans h02_3.2
    · exact (hr3_swap12 1 2 3 (by decide) (by decide) (by decide)).trans
        (h12_3.2.trans h01_3.1.symm)
    · exact absurd rfl hij
  have hr3_dvd_r2 : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → r3 i j k ∣ r2 i j := by
    intro i j k hij hik hjk
    by_cases hi3 : i = 3
    · subst hi3
      have h1 : r2 3 j = c := (hr2_comm 3 j hij).trans (hr2_3 j hij.symm)
      have h2 : r3 3 j k = c := by
        have hs1 : r3 3 j k = r3 j 3 k := hr3_swap12 j 3 k hij.symm hjk hik
        have hs2 : r3 j 3 k = r3 j k 3 := hr3_swap23 j k 3 hjk hij.symm hik.symm
        exact hs1.trans (hs2.trans (hr3_with3 j k hjk hij.symm hik.symm))
      rw [h1, h2]
    · by_cases hj3 : j = 3
      · subst hj3
        have h1 : r2 i 3 = c := hr2_3 i hi3
        have h2 : r3 i 3 k = c :=
          (hr3_swap23 i k 3 hik hi3 hjk.symm).trans (hr3_with3 i k hik hi3 hjk.symm)
        rw [h1, h2]
      · rw [hr2_012 i j hij hi3 hj3]
        by_cases hk3 : k = 3
        · subst hk3
          rw [hr3_with3 i j hij hi3 hj3]
          rcases hc_val with hc | hc
          · rw [hc]; exact one_dvd 2
          · rw [hc]
        · rw [hr3_012 i j k hij hik hjk hi3 hj3 hk3]
  have hrel_dvd : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      (H i ⊓ H j ⊓ H k).index / (H i ⊓ H j).index ∣ q k := by
    intro i j k hij hik hjk
    let d := (H i ⊓ H j ⊓ H k).index / (H i ⊓ H j).index
    have hd_eq : (H i ⊓ H j).index * d = (H i ⊓ H j ⊓ H k).index :=
      Nat.mul_div_cancel' (Subgroup.index_dvd_of_le inf_le_left)
    rw [hidx2 i j hij, hidx3 i j k hij hik hjk] at hd_eq
    have hpos3 : 0 < 3 * q i * q j := Nat.mul_pos (Nat.mul_pos (by omega) (hqpos i)) (hqpos j)
    have hmul : r2 i j * d = q k * r3 i j k := by
      apply Nat.eq_of_mul_eq_mul_left hpos3
      calc 3 * q i * q j * (r2 i j * d) = 3 * q i * q j * r2 i j * d := by ring
        _ = 3 * q i * q j * q k * r3 i j k := hd_eq
        _ = 3 * q i * q j * (q k * r3 i j k) := by ring
    obtain ⟨t, ht⟩ := hr3_dvd_r2 i j k hij hik hjk
    have hr3p : 0 < r3 i j k := hr3_pos i j k hij hik hjk
    have htd : t * d = q k := by
      apply Nat.eq_of_mul_eq_mul_left hr3p
      calc r3 i j k * (t * d) = (r3 i j k * t) * d := by ring
        _ = r2 i j * d := by rw [← ht]
        _ = q k * r3 i j k := hmul
        _ = r3 i j k * q k := by ring
    exact ⟨t, by rw [← htd, mul_comm]⟩
  intro i j k l hij hik hil hjk hjl hkl
  have hd1 : (H i ⊓ H j ⊓ H k).index / (H i ⊓ H j).index ∣ q k := hrel_dvd i j k hij hik hjk
  have hd2 : (H i ⊓ H j ⊓ H l).index / (H i ⊓ H j).index ∣ q l := hrel_dvd i j l hij hil hjl
  have hcop : Nat.Coprime ((H i ⊓ H j ⊓ H k).index / (H i ⊓ H j).index)
      ((H i ⊓ H j ⊓ H l).index / (H i ⊓ H j).index) :=
    ((hqcop k l hkl).coprime_dvd_left hd1).coprime_dvd_right hd2
  exact mul_eq_of_coprime_index_div inf_le_left inf_le_left
    ((H i ⊓ H j ⊓ H k).index / (H i ⊓ H j).index)
    ((H i ⊓ H j ⊓ H l).index / (H i ⊓ H j).index)
    (Nat.mul_div_cancel' (Subgroup.index_dvd_of_le (inf_le_left : H i ⊓ H j ⊓ H k ≤ H i ⊓ H j)))
    (Nat.mul_div_cancel' (Subgroup.index_dvd_of_le (inf_le_left : H i ⊓ H j ⊓ H l ≤ H i ⊓ H j)))
    hcop

/-- Second half of Case 2: construct `K_k ≤ H_k` and `M = ⨆_m T_m` of index `6`, and split
`a_0 H_0, a_1 H_1, a_2 H_2` to obtain `7` pairwise disjoint left cosets of `M`. -/
private theorem sun_four_case2_contradiction {G : Type*} [Group G] [Finite G]
    (H : Fin 4 → Subgroup G) (a : Fin 4 → G)
    (hdisj : Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))))
    (q : Fin 4 → ℕ)
    (hqpos : ∀ i, 0 < q i)
    (hidx : ∀ i, (H i).index = 3 * q i)
    (hidx01 : (H 0 ⊓ H 1).index = 6 * q 0 * q 1)
    (hidx02 : (H 0 ⊓ H 2).index = 6 * q 0 * q 2)
    (hidx12 : (H 1 ⊓ H 2).index = 6 * q 1 * q 2)
    (hidx012 : (H 0 ⊓ H 1 ⊓ H 2).index = 6 * q 0 * q 1 * q 2)
    (htriple_mul : ∀ i j k l : Fin 4, i ≠ j → i ≠ k → i ≠ l → j ≠ k → j ≠ l → k ≠ l →
      ((H i ⊓ H j ⊓ H k : Subgroup G) : Set G) * ((H i ⊓ H j ⊓ H l : Subgroup G) : Set G) =
        ((H i ⊓ H j : Subgroup G) : Set G)) : False := by
  let T : Fin 4 → Subgroup G := fun m => match m.val with
    | 0 => H 1 ⊓ H 2 ⊓ H 3
    | 1 => H 0 ⊓ H 2 ⊓ H 3
    | 2 => H 0 ⊓ H 1 ⊓ H 3
    | _ => H 0 ⊓ H 1 ⊓ H 2
  have hT0 : T 0 = H 1 ⊓ H 2 ⊓ H 3 := rfl
  have hT1 : T 1 = H 0 ⊓ H 2 ⊓ H 3 := rfl
  have hT2 : T 2 = H 0 ⊓ H 1 ⊓ H 3 := rfl
  have hT3 : T 3 = H 0 ⊓ H 1 ⊓ H 2 := rfl
  have h23 : (T 2 : Set G) * (T 3 : Set G) = ((H 0 ⊓ H 1 : Subgroup G) : Set G) := by
    rw [hT2, hT3]
    exact htriple_mul 0 1 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h32 : (T 3 : Set G) * (T 2 : Set G) = ((H 0 ⊓ H 1 : Subgroup G) : Set G) := by
    rw [hT3, hT2]
    exact htriple_mul 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hT3_021 : T 3 = H 0 ⊓ H 2 ⊓ H 1 := by rw [hT3]; ext x; simp only [Subgroup.mem_inf]; tauto
  have h13 : (T 1 : Set G) * (T 3 : Set G) = ((H 0 ⊓ H 2 : Subgroup G) : Set G) := by
    rw [hT1, hT3_021]
    exact htriple_mul 0 2 3 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h31 : (T 3 : Set G) * (T 1 : Set G) = ((H 0 ⊓ H 2 : Subgroup G) : Set G) := by
    rw [hT3_021, hT1]
    exact htriple_mul 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hT1_032 : T 1 = H 0 ⊓ H 3 ⊓ H 2 := by rw [hT1]; ext x; simp only [Subgroup.mem_inf]; tauto
  have hT2_031 : T 2 = H 0 ⊓ H 3 ⊓ H 1 := by rw [hT2]; ext x; simp only [Subgroup.mem_inf]; tauto
  have h12 : (T 1 : Set G) * (T 2 : Set G) = ((H 0 ⊓ H 3 : Subgroup G) : Set G) := by
    rw [hT1_032, hT2_031]
    exact htriple_mul 0 3 2 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h21 : (T 2 : Set G) * (T 1 : Set G) = ((H 0 ⊓ H 3 : Subgroup G) : Set G) := by
    rw [hT2_031, hT1_032]
    exact htriple_mul 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hT3_120 : T 3 = H 1 ⊓ H 2 ⊓ H 0 := by rw [hT3]; ext x; simp only [Subgroup.mem_inf]; tauto
  have h03 : (T 0 : Set G) * (T 3 : Set G) = ((H 1 ⊓ H 2 : Subgroup G) : Set G) := by
    rw [hT0, hT3_120]
    exact htriple_mul 1 2 3 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h30 : (T 3 : Set G) * (T 0 : Set G) = ((H 1 ⊓ H 2 : Subgroup G) : Set G) := by
    rw [hT3_120, hT0]
    exact htriple_mul 1 2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hT0_132 : T 0 = H 1 ⊓ H 3 ⊓ H 2 := by rw [hT0]; ext x; simp only [Subgroup.mem_inf]; tauto
  have hT2_130 : T 2 = H 1 ⊓ H 3 ⊓ H 0 := by rw [hT2]; ext x; simp only [Subgroup.mem_inf]; tauto
  have h02 : (T 0 : Set G) * (T 2 : Set G) = ((H 1 ⊓ H 3 : Subgroup G) : Set G) := by
    rw [hT0_132, hT2_130]
    exact htriple_mul 1 3 2 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h20 : (T 2 : Set G) * (T 0 : Set G) = ((H 1 ⊓ H 3 : Subgroup G) : Set G) := by
    rw [hT2_130, hT0_132]
    exact htriple_mul 1 3 0 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hT0_231 : T 0 = H 2 ⊓ H 3 ⊓ H 1 := by rw [hT0]; ext x; simp only [Subgroup.mem_inf]; tauto
  have hT1_230 : T 1 = H 2 ⊓ H 3 ⊓ H 0 := by rw [hT1]; ext x; simp only [Subgroup.mem_inf]; tauto
  have h01 : (T 0 : Set G) * (T 1 : Set G) = ((H 2 ⊓ H 3 : Subgroup G) : Set G) := by
    rw [hT0_231, hT1_230]
    exact htriple_mul 2 3 1 0 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have h10 : (T 1 : Set G) * (T 0 : Set G) = ((H 2 ⊓ H 3 : Subgroup G) : Set G) := by
    rw [hT1_230, hT0_231]
    exact htriple_mul 2 3 0 1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have hTcomm : ∀ m n : Fin 4, (T m : Set G) * (T n : Set G) = (T n : Set G) * (T m : Set G) := by
    intro m n
    rcases fin4_eq m with rfl | rfl | rfl | rfl <;> rcases fin4_eq n with rfl | rfl | rfl | rfl
    · rfl
    · exact h01.trans h10.symm
    · exact h02.trans h20.symm
    · exact h03.trans h30.symm
    · exact h10.trans h01.symm
    · rfl
    · exact h12.trans h21.symm
    · exact h13.trans h31.symm
    · exact h20.trans h02.symm
    · exact h21.trans h12.symm
    · rfl
    · exact h23.trans h32.symm
    · exact h30.trans h03.symm
    · exact h31.trans h13.symm
    · exact h32.trans h23.symm
    · rfl
  let K : Fin 4 → Subgroup G := fun k => match k.val with
    | 0 => T 1 ⊔ T 2 ⊔ T 3
    | 1 => T 0 ⊔ T 2 ⊔ T 3
    | 2 => T 0 ⊔ T 1 ⊔ T 3
    | _ => T 0 ⊔ T 1 ⊔ T 2
  have hK0_def : K 0 = T 1 ⊔ T 2 ⊔ T 3 := rfl
  have hK1_def : K 1 = T 0 ⊔ T 2 ⊔ T 3 := rfl
  have hK2_def : K 2 = T 0 ⊔ T 1 ⊔ T 3 := rfl
  have hK3_def : K 3 = T 0 ⊔ T 1 ⊔ T 2 := rfl
  let M : Subgroup G := T 0 ⊔ T 1 ⊔ T 2 ⊔ T 3
  have hK_le : ∀ k : Fin 4, K k ≤ H k := by
    intro k
    rcases fin4_eq k with rfl | rfl | rfl | rfl
    · rw [hK0_def, hT1, hT2, hT3]
      exact sup_le (sup_le (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_left))
        (inf_le_left.trans inf_le_left)
    · rw [hK1_def, hT0, hT2, hT3]
      exact sup_le (sup_le (inf_le_left.trans inf_le_left) (inf_le_left.trans inf_le_right))
        (inf_le_left.trans inf_le_right)
    · rw [hK2_def, hT0, hT1, hT3]
      exact sup_le (sup_le (inf_le_left.trans inf_le_right) (inf_le_left.trans inf_le_right))
        inf_le_right
    · rw [hK3_def, hT0, hT1, hT2]
      exact sup_le (sup_le inf_le_right inf_le_right) inf_le_right
  have hK_le_M : ∀ k : Fin 4, K k ≤ M := by
    intro k
    rcases fin4_eq k with rfl | rfl | rfl | rfl
    · rw [hK0_def]
      exact sup_le (sup_le (le_sup_of_le_left (le_sup_of_le_left le_sup_right))
        (le_sup_of_le_left le_sup_right)) le_sup_right
    · rw [hK1_def]
      exact sup_le (sup_le (le_sup_of_le_left (le_sup_of_le_left le_sup_left))
        (le_sup_of_le_left le_sup_right)) le_sup_right
    · rw [hK2_def]
      exact sup_le (sup_le (le_sup_of_le_left (le_sup_of_le_left le_sup_left))
        (le_sup_of_le_left (le_sup_of_le_left le_sup_right))) le_sup_right
    · rw [hK3_def]
      exact le_sup_left
  have hT_le_K : ∀ m k : Fin 4, m ≠ k → T m ≤ K k := by
    intro m k hmk
    rcases fin4_eq m with rfl | rfl | rfl | rfl <;> rcases fin4_eq k with rfl | rfl | rfl | rfl
    · exact absurd rfl hmk
    · rw [hK1_def]; exact le_sup_of_le_left le_sup_left
    · rw [hK2_def]; exact le_sup_of_le_left le_sup_left
    · rw [hK3_def]; exact le_sup_of_le_left le_sup_left
    · rw [hK0_def]; exact le_sup_of_le_left le_sup_left
    · exact absurd rfl hmk
    · rw [hK2_def]; exact le_sup_of_le_left le_sup_right
    · rw [hK3_def]; exact le_sup_of_le_left le_sup_right
    · rw [hK0_def]; exact le_sup_of_le_left le_sup_right
    · rw [hK1_def]; exact le_sup_of_le_left le_sup_right
    · exact absurd rfl hmk
    · rw [hK3_def]; exact le_sup_right
    · rw [hK0_def]; exact le_sup_right
    · rw [hK1_def]; exact le_sup_right
    · rw [hK2_def]; exact le_sup_right
    · exact absurd rfl hmk
  have hK0 : (K 0 : Set G) = (T 1 : Set G) * (T 2 : Set G) * (T 3 : Set G) := by
    rw [hK0_def]; exact coe_sup3_eq_mul (T 1) (T 2) (T 3) (hTcomm 1 2) (hTcomm 1 3) (hTcomm 2 3)
  have hK1 : (K 1 : Set G) = (T 0 : Set G) * (T 2 : Set G) * (T 3 : Set G) := by
    rw [hK1_def]; exact coe_sup3_eq_mul (T 0) (T 2) (T 3) (hTcomm 0 2) (hTcomm 0 3) (hTcomm 2 3)
  have hK2 : (K 2 : Set G) = (T 0 : Set G) * (T 1 : Set G) * (T 3 : Set G) := by
    rw [hK2_def]; exact coe_sup3_eq_mul (T 0) (T 1) (T 3) (hTcomm 0 1) (hTcomm 0 3) (hTcomm 1 3)
  have hK3 : (K 3 : Set G) = (T 0 : Set G) * (T 1 : Set G) * (T 2 : Set G) := by
    rw [hK3_def]; exact coe_sup3_eq_mul (T 0) (T 1) (T 2) (hTcomm 0 1) (hTcomm 0 2) (hTcomm 1 2)
  have hM : (M : Set G) = (T 0 : Set G) * (T 1 : Set G) * (T 2 : Set G) * (T 3 : Set G) :=
    coe_sup4_eq_mul (T 0) (T 1) (T 2) (T 3)
      (hTcomm 0 1) (hTcomm 0 2) (hTcomm 0 3) (hTcomm 1 2) (hTcomm 1 3) (hTcomm 2 3)
  have hM_TK : ∀ j : Fin 4, (M : Set G) = (T j : Set G) * (K j : Set G) := by
    intro j
    rcases fin4_eq j with rfl | rfl | rfl | rfl
    · rw [hM, hK0]; simp only [mul_assoc]
    · calc (M : Set G)
          = (T 0 : Set G) * (T 1 : Set G) * (T 2 : Set G) * (T 3 : Set G) := hM
        _ = ((T 1 : Set G) * (T 0 : Set G)) * (T 2 : Set G) * (T 3 : Set G) := by rw [hTcomm 0 1]
        _ = (T 1 : Set G) * ((T 0 : Set G) * (T 2 : Set G) * (T 3 : Set G)) := by
            simp only [mul_assoc]
        _ = (T 1 : Set G) * (K 1 : Set G) := by rw [hK1]
    · calc (M : Set G)
          = (T 0 : Set G) * (T 1 : Set G) * (T 2 : Set G) * (T 3 : Set G) := hM
        _ = (T 0 : Set G) * ((T 1 : Set G) * (T 2 : Set G)) * (T 3 : Set G) := by
            simp only [mul_assoc]
        _ = (T 0 : Set G) * ((T 2 : Set G) * (T 1 : Set G)) * (T 3 : Set G) := by rw [hTcomm 1 2]
        _ = ((T 0 : Set G) * (T 2 : Set G)) * (T 1 : Set G) * (T 3 : Set G) := by
            simp only [mul_assoc]
        _ = ((T 2 : Set G) * (T 0 : Set G)) * (T 1 : Set G) * (T 3 : Set G) := by rw [hTcomm 0 2]
        _ = (T 2 : Set G) * ((T 0 : Set G) * (T 1 : Set G) * (T 3 : Set G)) := by
            simp only [mul_assoc]
        _ = (T 2 : Set G) * (K 2 : Set G) := by rw [hK2]
    · calc (M : Set G)
          = (T 0 : Set G) * (T 1 : Set G) * ((T 2 : Set G) * (T 3 : Set G)) := by
            rw [hM]; simp only [mul_assoc]
        _ = (T 0 : Set G) * (T 1 : Set G) * ((T 3 : Set G) * (T 2 : Set G)) := by rw [hTcomm 2 3]
        _ = (T 0 : Set G) * ((T 1 : Set G) * (T 3 : Set G)) * (T 2 : Set G) := by
            simp only [mul_assoc]
        _ = (T 0 : Set G) * ((T 3 : Set G) * (T 1 : Set G)) * (T 2 : Set G) := by rw [hTcomm 1 3]
        _ = ((T 0 : Set G) * (T 3 : Set G)) * (T 1 : Set G) * (T 2 : Set G) := by
            simp only [mul_assoc]
        _ = ((T 3 : Set G) * (T 0 : Set G)) * (T 1 : Set G) * (T 2 : Set G) := by rw [hTcomm 0 3]
        _ = (T 3 : Set G) * ((T 0 : Set G) * (T 1 : Set G) * (T 2 : Set G)) := by
            simp only [mul_assoc]
        _ = (T 3 : Set G) * (K 3 : Set G) := by rw [hK3]
  have hM_eq_mul : ∀ i j : Fin 4, i ≠ j → (M : Set G) = (K i : Set G) * (K j : Set G) := by
    intro i j hij
    refine Set.Subset.antisymm ?_
      (Subgroup.mul_subset (fun _ hx => hK_le_M i hx) (fun _ hx => hK_le_M j hx))
    rw [hM_TK j]
    exact Set.mul_subset_mul_right fun _ hx => hT_le_K j i hij.symm hx
  have hinf_sub_K : ∀ i j m n : Fin 4, m ≠ i → n ≠ i → m ≠ j → n ≠ j →
      (T m : Set G) * (T n : Set G) = ((H i ⊓ H j : Subgroup G) : Set G) →
      K i ⊓ K j = H i ⊓ H j := by
    intro i j m n hmi hni hmj hnj hmn
    refine le_antisymm (inf_le_inf (hK_le i) (hK_le j)) ?_
    intro x hx
    have hx' : x ∈ (T m : Set G) * (T n : Set G) := by rw [hmn]; exact hx
    obtain ⟨u, hu, v, hv, rfl⟩ := Set.mem_mul.mp hx'
    exact Subgroup.mem_inf.mpr
      ⟨(K i).mul_mem (hT_le_K m i hmi hu) (hT_le_K n i hni hv),
       (K j).mul_mem (hT_le_K m j hmj hu) (hT_le_K n j hnj hv)⟩
  have hK_inf : ∀ i j : Fin 4, i ≠ j → K i ⊓ K j = H i ⊓ H j := by
    intro i j hij
    rcases fin4_eq i with rfl | rfl | rfl | rfl <;> rcases fin4_eq j with rfl | rfl | rfl | rfl
    · exact absurd rfl hij
    · exact hinf_sub_K 0 1 2 3 (by decide) (by decide) (by decide) (by decide) h23
    · exact hinf_sub_K 0 2 1 3 (by decide) (by decide) (by decide) (by decide) h13
    · exact hinf_sub_K 0 3 1 2 (by decide) (by decide) (by decide) (by decide) h12
    · rw [inf_comm (K 1) (K 0), inf_comm (H 1) (H 0)]
      exact hinf_sub_K 0 1 2 3 (by decide) (by decide) (by decide) (by decide) h23
    · exact absurd rfl hij
    · exact hinf_sub_K 1 2 0 3 (by decide) (by decide) (by decide) (by decide) h03
    · exact hinf_sub_K 1 3 0 2 (by decide) (by decide) (by decide) (by decide) h02
    · rw [inf_comm (K 2) (K 0), inf_comm (H 2) (H 0)]
      exact hinf_sub_K 0 2 1 3 (by decide) (by decide) (by decide) (by decide) h13
    · rw [inf_comm (K 2) (K 1), inf_comm (H 2) (H 1)]
      exact hinf_sub_K 1 2 0 3 (by decide) (by decide) (by decide) (by decide) h03
    · exact absurd rfl hij
    · exact hinf_sub_K 2 3 0 1 (by decide) (by decide) (by decide) (by decide) h01
    · rw [inf_comm (K 3) (K 0), inf_comm (H 3) (H 0)]
      exact hinf_sub_K 0 3 1 2 (by decide) (by decide) (by decide) (by decide) h12
    · rw [inf_comm (K 3) (K 1), inf_comm (H 3) (H 1)]
      exact hinf_sub_K 1 3 0 2 (by decide) (by decide) (by decide) (by decide) h02
    · rw [inf_comm (K 3) (K 2), inf_comm (H 3) (H 2)]
      exact hinf_sub_K 2 3 0 1 (by decide) (by decide) (by decide) (by decide) h01
    · exact absurd rfl hij
  have hK0_prod : (K 0 : Set G) =
      ((H 0 ⊓ H 1 : Subgroup G) : Set G) * ((H 0 ⊓ H 2 : Subgroup G) : Set G) := by
    symm
    calc ((H 0 ⊓ H 1 : Subgroup G) : Set G) * ((H 0 ⊓ H 2 : Subgroup G) : Set G)
        = ((T 2 : Set G) * (T 3 : Set G)) * ((T 3 : Set G) * (T 1 : Set G)) := by rw [← h23, ← h31]
      _ = (T 2 : Set G) * ((T 3 : Set G) * (T 3 : Set G)) * (T 1 : Set G) := by simp only [mul_assoc]
      _ = (T 2 : Set G) * ((T 3 : Set G) * (T 1 : Set G)) := by rw [coe_mul_coe, mul_assoc]
      _ = (T 2 : Set G) * ((T 1 : Set G) * (T 3 : Set G)) := by rw [hTcomm 3 1]
      _ = ((T 2 : Set G) * (T 1 : Set G)) * (T 3 : Set G) := (mul_assoc _ _ _).symm
      _ = ((T 1 : Set G) * (T 2 : Set G)) * (T 3 : Set G) := by rw [hTcomm 2 1]
      _ = (K 0 : Set G) := hK0.symm
  have hK1_prod : (K 1 : Set G) =
      ((H 0 ⊓ H 1 : Subgroup G) : Set G) * ((H 1 ⊓ H 2 : Subgroup G) : Set G) := by
    symm
    calc ((H 0 ⊓ H 1 : Subgroup G) : Set G) * ((H 1 ⊓ H 2 : Subgroup G) : Set G)
        = ((T 2 : Set G) * (T 3 : Set G)) * ((T 3 : Set G) * (T 0 : Set G)) := by rw [← h23, ← h30]
      _ = (T 2 : Set G) * ((T 3 : Set G) * (T 3 : Set G)) * (T 0 : Set G) := by simp only [mul_assoc]
      _ = (T 2 : Set G) * ((T 3 : Set G) * (T 0 : Set G)) := by rw [coe_mul_coe, mul_assoc]
      _ = (T 2 : Set G) * ((T 0 : Set G) * (T 3 : Set G)) := by rw [hTcomm 3 0]
      _ = ((T 2 : Set G) * (T 0 : Set G)) * (T 3 : Set G) := (mul_assoc _ _ _).symm
      _ = ((T 0 : Set G) * (T 2 : Set G)) * (T 3 : Set G) := by rw [hTcomm 2 0]
      _ = (K 1 : Set G) := hK1.symm
  have hK2_prod : (K 2 : Set G) =
      ((H 0 ⊓ H 2 : Subgroup G) : Set G) * ((H 1 ⊓ H 2 : Subgroup G) : Set G) := by
    symm
    calc ((H 0 ⊓ H 2 : Subgroup G) : Set G) * ((H 1 ⊓ H 2 : Subgroup G) : Set G)
        = ((T 1 : Set G) * (T 3 : Set G)) * ((T 3 : Set G) * (T 0 : Set G)) := by rw [← h13, ← h30]
      _ = (T 1 : Set G) * ((T 3 : Set G) * (T 3 : Set G)) * (T 0 : Set G) := by simp only [mul_assoc]
      _ = (T 1 : Set G) * ((T 3 : Set G) * (T 0 : Set G)) := by rw [coe_mul_coe, mul_assoc]
      _ = (T 1 : Set G) * ((T 0 : Set G) * (T 3 : Set G)) := by rw [hTcomm 3 0]
      _ = ((T 1 : Set G) * (T 0 : Set G)) * (T 3 : Set G) := (mul_assoc _ _ _).symm
      _ = ((T 0 : Set G) * (T 1 : Set G)) * (T 3 : Set G) := by rw [hTcomm 1 0]
      _ = (K 2 : Set G) := hK2.symm
  have hcard_K_aux (L X Y : Subgroup G) (qk qi qj : ℕ)
      (hqk : 0 < qk) (hqi : 0 < qi) (hqj : 0 < qj)
      (hL : (L : Set G) = (X : Set G) * (Y : Set G))
      (hX : X.index = 6 * qk * qi) (hY : Y.index = 6 * qk * qj)
      (hXY : (X ⊓ Y).index = 6 * qk * qi * qj) :
      6 * qk * Nat.card L = Nat.card G := by
    have h := ncard_mul_mul_indices X Y
    rw [← hL, ncard_coe_subgroup L, hX, hY, hXY] at h
    have hpos : 0 < 6 * qk * qi * qj :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hqk) hqi) hqj
    apply Nat.eq_of_mul_eq_mul_right hpos
    calc 6 * qk * Nat.card L * (6 * qk * qi * qj)
        = Nat.card L * (6 * qk * qi) * (6 * qk * qj) := by ring
      _ = Nat.card G * (6 * qk * qi * qj) := h
  have hK0_card : 6 * q 0 * Nat.card (K 0) = Nat.card G :=
    hcard_K_aux (K 0) (H 0 ⊓ H 1) (H 0 ⊓ H 2) (q 0) (q 1) (q 2)
      (hqpos 0) (hqpos 1) (hqpos 2) hK0_prod hidx01 hidx02
      (by
        have heq : (H 0 ⊓ H 1) ⊓ (H 0 ⊓ H 2) = H 0 ⊓ H 1 ⊓ H 2 := by
          ext x; simp only [Subgroup.mem_inf]; tauto
        rw [heq, hidx012])
  have hK1_card : 6 * q 1 * Nat.card (K 1) = Nat.card G :=
    hcard_K_aux (K 1) (H 0 ⊓ H 1) (H 1 ⊓ H 2) (q 1) (q 0) (q 2)
      (hqpos 1) (hqpos 0) (hqpos 2) hK1_prod
      (by rw [hidx01]; ring) hidx12
      (by
        have heq : (H 0 ⊓ H 1) ⊓ (H 1 ⊓ H 2) = H 0 ⊓ H 1 ⊓ H 2 := by
          ext x; simp only [Subgroup.mem_inf]; tauto
        rw [heq, hidx012]; ring)
  have hK2_card : 6 * q 2 * Nat.card (K 2) = Nat.card G :=
    hcard_K_aux (K 2) (H 0 ⊓ H 2) (H 1 ⊓ H 2) (q 2) (q 0) (q 1)
      (hqpos 2) (hqpos 0) (hqpos 1) hK2_prod
      (by rw [hidx02]; ring) (by rw [hidx12]; ring)
      (by
        have heq : (H 0 ⊓ H 2) ⊓ (H 1 ⊓ H 2) = H 0 ⊓ H 1 ⊓ H 2 := by
          ext x; simp only [Subgroup.mem_inf]; tauto
        rw [heq, hidx012]; ring)
  have h6M : 6 * Nat.card M = Nat.card G := by
    have hmul := card_mul_mul_card_inf (K 0) (K 1)
    rw [← hM_eq_mul 0 1 (by decide), ncard_coe_subgroup M, hK_inf 0 1 (by decide)] at hmul
    have h01card : 6 * q 0 * q 1 * Nat.card (H 0 ⊓ H 1 : Subgroup G) = Nat.card G :=
      hidx01 ▸ (H 0 ⊓ H 1).index_mul_card
    have hn : 0 < Nat.card G := Nat.card_pos
    apply Nat.eq_of_mul_eq_mul_right hn
    calc 6 * Nat.card M * Nat.card G
        = 6 * Nat.card M * (6 * q 0 * q 1 * Nat.card (H 0 ⊓ H 1 : Subgroup G)) := by rw [h01card]
      _ = 36 * q 0 * q 1 * (Nat.card M * Nat.card (H 0 ⊓ H 1 : Subgroup G)) := by ring
      _ = 36 * q 0 * q 1 * (Nat.card (K 0) * Nat.card (K 1)) := by rw [hmul]
      _ = (6 * q 0 * Nat.card (K 0)) * (6 * q 1 * Nat.card (K 1)) := by ring
      _ = Nat.card G * Nat.card G := by rw [hK0_card, hK1_card]
  have hex_diff : ∀ k : Fin 4, 6 * q k * Nat.card (K k) = Nat.card G →
      ∃ g : G, g ∈ H k ∧ g ∉ K k := by
    intro k hKk
    have hHk : 3 * q k * Nat.card (H k) = Nat.card G := hidx k ▸ (H k).index_mul_card
    have h2K : 2 * Nat.card (K k) = Nat.card (H k) := by
      apply Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (by omega : 0 < 3) (hqpos k))
      calc 3 * q k * (2 * Nat.card (K k)) = 6 * q k * Nat.card (K k) := by ring
        _ = Nat.card G := hKk
        _ = 3 * q k * Nat.card (H k) := hHk.symm
    by_contra hall
    have heq : (K k : Set G) = (H k : Set G) := by
      refine Set.Subset.antisymm (fun _ hx => hK_le k hx) ?_
      intro g hg
      by_contra hnotK
      exact hall ⟨g, hg, hnotK⟩
    have hcard_eq : Nat.card (K k) = Nat.card (H k) := by
      rw [← ncard_coe_subgroup (K k), ← ncard_coe_subgroup (H k), heq]
    have hKpos : 0 < Nat.card (K k) := Nat.card_pos
    omega
  obtain ⟨g₀, hg₀H, hg₀K⟩ := hex_diff 0 hK0_card
  obtain ⟨g₁, hg₁H, hg₁K⟩ := hex_diff 1 hK1_card
  obtain ⟨g₂, hg₂H, hg₂K⟩ := hex_diff 2 hK2_card
  let b : Fin 7 → G := fun p => match p.val with
    | 0 => a 0
    | 1 => a 1
    | 2 => a 2
    | 3 => a 3
    | 4 => a 0 * g₀
    | 5 => a 1 * g₁
    | _ => a 2 * g₂
  have hb0 : b 0 = a 0 := rfl
  have hb1 : b 1 = a 1 := rfl
  have hb2 : b 2 = a 2 := rfl
  have hb3 : b 3 = a 3 := rfl
  have hb4 : b 4 = a 0 * g₀ := rfl
  have hb5 : b 5 = a 1 * g₁ := rfl
  have hb6 : b 6 = a 2 * g₂ := rfl
  let owner : Fin 7 → Fin 4 := fun p => ⟨p.val % 4, Nat.mod_lt _ (by omega)⟩
  have ho0 : owner 0 = 0 := rfl
  have ho1 : owner 1 = 1 := rfl
  have ho2 : owner 2 = 2 := rfl
  have ho3 : owner 3 = 3 := rfl
  have ho4 : owner 4 = 0 := rfl
  have ho5 : owner 5 = 1 := rfl
  have ho6 : owner 6 = 2 := rfl
  have hsub_coset : ∀ p : Fin 7,
      b p • (K (owner p) : Set G) ⊆ a (owner p) • (H (owner p) : Set G) := by
    intro p
    rcases fin7_eq p with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [hb0, ho0]; rintro _ ⟨x, hx, rfl⟩; exact mem_leftCoset (a 0) (hK_le 0 hx)
    · rw [hb1, ho1]; rintro _ ⟨x, hx, rfl⟩; exact mem_leftCoset (a 1) (hK_le 1 hx)
    · rw [hb2, ho2]; rintro _ ⟨x, hx, rfl⟩; exact mem_leftCoset (a 2) (hK_le 2 hx)
    · rw [hb3, ho3]; rintro _ ⟨x, hx, rfl⟩; exact mem_leftCoset (a 3) (hK_le 3 hx)
    · rw [hb4, ho4]
      rintro _ ⟨x, hx, rfl⟩
      show a 0 * g₀ * x ∈ a 0 • (H 0 : Set G)
      rw [mul_assoc]
      exact mem_leftCoset (a 0) ((H 0).mul_mem hg₀H (hK_le 0 hx))
    · rw [hb5, ho5]
      rintro _ ⟨x, hx, rfl⟩
      show a 1 * g₁ * x ∈ a 1 • (H 1 : Set G)
      rw [mul_assoc]
      exact mem_leftCoset (a 1) ((H 1).mul_mem hg₁H (hK_le 1 hx))
    · rw [hb6, ho6]
      rintro _ ⟨x, hx, rfl⟩
      show a 2 * g₂ * x ∈ a 2 • (H 2 : Set G)
      rw [mul_assoc]
      exact mem_leftCoset (a 2) ((H 2).mul_mem hg₂H (hK_le 2 hx))
  have hsame_disj : ∀ (k : Fin 4) (g : G), k ≠ 3 → g ∈ H k → g ∉ K k →
      Disjoint (a k • (M : Set G)) ((a k * g) • (M : Set G)) := by
    intro k g hk3 hgH hgK
    rw [Set.disjoint_left]
    intro z hz1 hz2
    have h1 : (a k)⁻¹ * z ∈ M := (mem_leftCoset_iff (a k)).mp hz1
    have h2 : (a k * g)⁻¹ * z ∈ M := (mem_leftCoset_iff (a k * g)).mp hz2
    have hgM : g ∈ (M : Set G) := by
      have hm := M.mul_mem h1 (M.inv_mem h2)
      have heq : (a k)⁻¹ * z * ((a k * g)⁻¹ * z)⁻¹ = g := by
        rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left, inv_mul_cancel_left]
      exact heq ▸ hm
    rw [hM_eq_mul k 3 hk3] at hgM
    obtain ⟨u, hu, v, hv, huv⟩ := Set.mem_mul.mp hgM
    have hv_eq : v = u⁻¹ * g := by rw [← huv, inv_mul_cancel_left]
    have hvH : v ∈ H k := hv_eq.symm ▸ (H k).mul_mem ((H k).inv_mem (hK_le k hu)) hgH
    have hv3 : v ∈ H 3 := hK_le 3 hv
    have hvK : v ∈ K k := by
      have hv_inf : v ∈ H k ⊓ H 3 := Subgroup.mem_inf.mpr ⟨hvH, hv3⟩
      rw [← hK_inf k 3 hk3] at hv_inf
      exact (Subgroup.mem_inf.mp hv_inf).1
    exact hgK (huv ▸ (K k).mul_mem hu hvK)
  have hMdisj : Pairwise (fun p q : Fin 7 => Disjoint (b p • (M : Set G)) (b q • (M : Set G))) := by
    intro p q hpq
    by_cases hown : owner p = owner q
    · have hmod : p.val % 4 = q.val % 4 := congrArg Fin.val hown
      rcases fin7_owner_eq p q hpq hmod with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [hb0, hb4]; exact hsame_disj 0 g₀ (by decide) hg₀H hg₀K
      · rw [hb4, hb0]; exact (hsame_disj 0 g₀ (by decide) hg₀H hg₀K).symm
      · rw [hb1, hb5]; exact hsame_disj 1 g₁ (by decide) hg₁H hg₁K
      · rw [hb5, hb1]; exact (hsame_disj 1 g₁ (by decide) hg₁H hg₁K).symm
      · rw [hb2, hb6]; exact hsame_disj 2 g₂ (by decide) hg₂H hg₂K
      · rw [hb6, hb2]; exact (hsame_disj 2 g₂ (by decide) hg₂H hg₂K).symm
    · have hbase : Disjoint (b p • (K (owner p) : Set G)) (b q • (K (owner q) : Set G)) :=
        Disjoint.mono (hsub_coset p) (hsub_coset q) (hdisj hown)
      exact disjoint_coset_of_subset_mul (hM_eq_mul (owner p) (owner q) hown).subset hbase
  have h7M : 7 * Nat.card M ≤ Nat.card G := card_mul_le_of_disjoint_cosets M b hMdisj
  have hMpos : 0 < Nat.card M := Nat.card_pos
  omega

private theorem sun_four_normalized {G : Type*} [Group G] [Finite G]
    (H : Fin 4 → Subgroup G) (a : Fin 4 → G)
    (hdisj : Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G))))
    (hgcd : ∀ i j : Fin 4, i ≠ j → Nat.gcd (H i).index (H j).index = 3)
    (hodd : ∀ i : Fin 4, i ≠ 3 → ¬ (2 ∣ (H i).index / 3)) : False := by
  let q : Fin 4 → ℕ := fun i => (H i).index / 3
  have hqodd : ∀ i : Fin 4, i ≠ 3 → ¬ (2 ∣ q i) := hodd
  have hdvd3 : ∀ i : Fin 4, 3 ∣ (H i).index := by
    intro i
    rcases fin4_eq i with rfl | rfl | rfl | rfl
    · have h := Nat.gcd_dvd_left (H 0).index (H 1).index; rwa [hgcd 0 1 (by decide)] at h
    · have h := Nat.gcd_dvd_left (H 1).index (H 0).index; rwa [hgcd 1 0 (by decide)] at h
    · have h := Nat.gcd_dvd_left (H 2).index (H 0).index; rwa [hgcd 2 0 (by decide)] at h
    · have h := Nat.gcd_dvd_left (H 3).index (H 0).index; rwa [hgcd 3 0 (by decide)] at h
  have hidx : ∀ i : Fin 4, (H i).index = 3 * q i := fun i =>
    (Nat.mul_div_cancel' (hdvd3 i)).symm
  have hqpos : ∀ i : Fin 4, 0 < q i := by
    intro i
    have hpos : 0 < (H i).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have := hidx i
    omega
  have hqcop : ∀ i j : Fin 4, i ≠ j → Nat.Coprime (q i) (q j) := by
    intro i j hij
    have h := hgcd i j hij
    rw [hidx i, hidx j, Nat.gcd_mul_left] at h
    show Nat.gcd (q i) (q j) = 1
    omega
  let r2 : Fin 4 → Fin 4 → ℕ := fun i j => (H i ⊓ H j).index / (3 * q i * q j)
  have hidx2 : ∀ i j : Fin 4, i ≠ j → (H i ⊓ H j).index = 3 * q i * q j * r2 i j := by
    intro i j hij
    have hdvd : 3 * q i * q j ∣ (H i ⊓ H j).index :=
      dvd_mul_two_of_coprime (by omega) (hqcop i j hij)
        (hidx i ▸ Subgroup.index_dvd_of_le inf_le_left)
        (hidx j ▸ Subgroup.index_dvd_of_le inf_le_right)
    exact (Nat.mul_div_cancel' hdvd).symm
  have hr2_val : ∀ i j : Fin 4, i ≠ j → r2 i j = 1 ∨ r2 i j = 2 := by
    intro i j hij
    have h2 := hidx2 i j hij
    have hpos : 0 < (H i ⊓ H j).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    have hrpos : 0 < r2 i j := by
      by_contra h0
      have : r2 i j = 0 := by omega
      rw [this, mul_zero] at h2
      omega
    have hlt := index_inf_lt_of_disjoint (hdisj hij)
    rw [h2, hidx i, hidx j] at hlt
    have hlt' : (3 * q i * q j) * r2 i j < (3 * q i * q j) * 3 := by
      calc (3 * q i * q j) * r2 i j < (3 * q i) * (3 * q j) := hlt
        _ = (3 * q i * q j) * 3 := by ring
    have hrlt : r2 i j < 3 := Nat.lt_of_mul_lt_mul_left hlt'
    omega
  have hr2_comm : ∀ i j : Fin 4, i ≠ j → r2 i j = r2 j i := by
    intro i j hij
    have h1 := hidx2 i j hij
    have h2 := hidx2 j i hij.symm
    rw [inf_comm] at h2
    have hpos : 0 < 3 * q i * q j := Nat.mul_pos (Nat.mul_pos (by omega) (hqpos i)) (hqpos j)
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc 3 * q i * q j * r2 i j = (H i ⊓ H j).index := h1.symm
      _ = 3 * q j * q i * r2 j i := h2
      _ = 3 * q i * q j * r2 j i := by ring
  let r3 : Fin 4 → Fin 4 → Fin 4 → ℕ :=
    fun i j k => (H i ⊓ H j ⊓ H k).index / (3 * q i * q j * q k)
  have hidx3 : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      (H i ⊓ H j ⊓ H k).index = 3 * q i * q j * q k * r3 i j k := by
    intro i j k hij hik hjk
    have hdvd : 3 * q i * q j * q k ∣ (H i ⊓ H j ⊓ H k).index :=
      dvd_mul_three_of_coprime (by omega) (hqcop i j hij) (hqcop i k hik) (hqcop j k hjk)
        (hidx i ▸ Subgroup.index_dvd_of_le (inf_le_left.trans inf_le_left))
        (hidx j ▸ Subgroup.index_dvd_of_le (inf_le_left.trans inf_le_right))
        (hidx k ▸ Subgroup.index_dvd_of_le inf_le_right)
    exact (Nat.mul_div_cancel' hdvd).symm
  have hr3_pos : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → 0 < r3 i j k := by
    intro i j k hij hik hjk
    have h3 := hidx3 i j k hij hik hjk
    have hpos : 0 < (H i ⊓ H j ⊓ H k).index := Nat.pos_of_ne_zero Subgroup.index_ne_zero_of_finite
    by_contra h0
    have : r3 i j k = 0 := by omega
    rw [this, mul_zero] at h3
    omega
  have hr3_ie : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k →
      3 * (r2 i j + r2 i k + r2 j k) + r3 i j k <
        9 + r2 i j * r2 i k + r2 i j * r2 j k + r2 i k * r2 j k := by
    intro i j k hij hik hjk
    exact triple_ie_bound (H i) (H j) (H k) (a i) (a j) (a k)
      (hdisj hij) (hdisj hik) (hdisj hjk)
      (q i) (q j) (q k) (r2 i j) (r2 i k) (r2 j k) (r3 i j k)
      (hqpos i) (hqpos j) (hqpos k)
      (hidx i) (hidx j) (hidx k)
      (hidx2 i j hij) (hidx2 i k hik) (hidx2 j k hjk)
      (hidx3 i j k hij hik hjk)
  have hr2_dvd_r3 : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → k ≠ 3 → r2 i j ∣ r3 i j k := by
    intro i j k hij hik hjk hk3
    have hd : (H i ⊓ H j).index ∣ (H i ⊓ H j ⊓ H k).index := Subgroup.index_dvd_of_le inf_le_left
    rw [hidx2 i j hij, hidx3 i j k hij hik hjk] at hd
    have hpos3 : 0 < 3 * q i * q j := Nat.mul_pos (Nat.mul_pos (by omega) (hqpos i)) (hqpos j)
    have hd' : r2 i j ∣ q k * r3 i j k := by
      apply Nat.dvd_of_mul_dvd_mul_left hpos3
      have heq : 3 * q i * q j * q k * r3 i j k = 3 * q i * q j * (q k * r3 i j k) := by ring
      rw [← heq]
      exact hd
    rcases hr2_val i j hij with h1 | h2
    · rw [h1]; exact one_dvd _
    · rw [h2] at hd' ⊢
      exact (coprime_two_left_of_not_dvd (hqodd k hk3)).dvd_of_dvd_mul_left hd'
  have hr3_swap12 : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → r3 j i k = r3 i j k := by
    intro i j k hij hik hjk
    have h1 := hidx3 j i k hij.symm hjk hik
    have h2 := hidx3 i j k hij hik hjk
    rw [inf_comm (H j) (H i)] at h1
    have hpos : 0 < 3 * q i * q j * q k :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (hqpos i)) (hqpos j)) (hqpos k)
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc 3 * q i * q j * q k * r3 j i k = 3 * q j * q i * q k * r3 j i k := by ring
      _ = (H i ⊓ H j ⊓ H k).index := h1.symm
      _ = 3 * q i * q j * q k * r3 i j k := h2
  have hr3_swap23 : ∀ i j k : Fin 4, i ≠ j → i ≠ k → j ≠ k → r3 i k j = r3 i j k := by
    intro i j k hij hik hjk
    have h1 := hidx3 i k j hik hij hjk.symm
    have h2 := hidx3 i j k hij hik hjk
    have hinf_eq : H i ⊓ H k ⊓ H j = H i ⊓ H j ⊓ H k := by
      ext x; simp only [Subgroup.mem_inf]; tauto
    rw [hinf_eq] at h1
    have hpos : 0 < 3 * q i * q j * q k :=
      Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) (hqpos i)) (hqpos j)) (hqpos k)
    apply Nat.eq_of_mul_eq_mul_left hpos
    calc 3 * q i * q j * q k * r3 i k j = 3 * q i * q k * q j * r3 i k j := by ring
      _ = (H i ⊓ H j ⊓ H k).index := h1.symm
      _ = 3 * q i * q j * q k * r3 i j k := h2
  have hie012 := hr3_ie 0 1 2 (by decide) (by decide) (by decide)
  have hpos012 := hr3_pos 0 1 2 (by decide) (by decide) (by decide)
  have hd01 : r2 0 1 ∣ r3 0 1 2 := hr2_dvd_r3 0 1 2 (by decide) (by decide) (by decide) (by decide)
  have hd02 : r2 0 2 ∣ r3 0 1 2 := by
    rw [← hr3_swap23 0 1 2 (by decide) (by decide) (by decide)]
    exact hr2_dvd_r3 0 2 1 (by decide) (by decide) (by decide) (by decide)
  have hd12 : r2 1 2 ∣ r3 0 1 2 := by
    have hswap : r3 1 2 0 = r3 0 1 2 :=
      (hr3_swap23 1 0 2 (by decide) (by decide) (by decide)).trans
        (hr3_swap12 0 1 2 (by decide) (by decide) (by decide))
    rw [← hswap]
    exact hr2_dvd_r3 1 2 0 (by decide) (by decide) (by decide) (by decide)
  rcases hr2_val 0 1 (by decide) with h01 | h01 <;>
    rcases hr2_val 0 2 (by decide) with h02 | h02 <;>
    rcases hr2_val 1 2 (by decide) with h12 | h12
  · exact sun_four_case1 H a hdisj q r2 hqpos hqcop hqodd hidx hidx2 hr2_val hr2_comm h01 h02 h12
  · rw [h01, h02, h12] at hie012; rw [h12] at hd12; omega
  · rw [h01, h02, h12] at hie012; rw [h02] at hd02; omega
  · rw [h01, h02, h12] at hie012; rw [h02] at hd02; omega
  · rw [h01, h02, h12] at hie012; rw [h01] at hd01; omega
  · rw [h01, h02, h12] at hie012; rw [h01] at hd01; omega
  · rw [h01, h02, h12] at hie012; rw [h01] at hd01; omega
  · have h012 : r3 0 1 2 = 2 := by rw [h01, h02, h12] at hie012; rw [h01] at hd01; omega
    have htm := sun_four_case2_triple_mul H q r2 r3 hqpos hqcop hidx2 hidx3 hr2_val hr2_comm
      hr3_pos hr3_ie hr2_dvd_r3 hr3_swap12 hr3_swap23 h01 h02 h12 h012
    exact sun_four_case2_contradiction H a hdisj q hqpos hidx
      (by rw [hidx2 0 1 (by decide), h01]; ring)
      (by rw [hidx2 0 2 (by decide), h02]; ring)
      (by rw [hidx2 1 2 (by decide), h12]; ring)
      (by rw [hidx3 0 1 2 (by decide) (by decide) (by decide), h012]; ring)
      htm

private theorem sun_four {G : Type*} [Group G] [Finite G]
    (H : Fin 4 → Subgroup G) (a : Fin 4 → G)
    (hdisj : Pairwise (fun i j => Disjoint (a i • (H i : Set G)) (a j • (H j : Set G)))) :
    ∃ i j : Fin 4, i < j ∧ 4 ≤ Nat.gcd (H i).index (H j).index := by
  by_contra hnot
  have hlt : ∀ i j : Fin 4, i ≠ j → Nat.gcd (H i).index (H j).index < 4 := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact lt_of_not_ge fun hge => hnot ⟨i, j, h, hge⟩
    · rw [Nat.gcd_comm]
      exact lt_of_not_ge fun hge => hnot ⟨j, i, h, hge⟩
  have hgcd : ∀ i j : Fin 4, i ≠ j → Nat.gcd (H i).index (H j).index = 3 :=
    gcd_eq_three_of_four H a hdisj hlt
  let q : Fin 4 → ℕ := fun i => (H i).index / 3
  have hqcop : ∀ i j : Fin 4, i ≠ j → Nat.Coprime (q i) (q j) := by
    intro i j hij
    have hdvd_i : 3 ∣ (H i).index := hgcd i j hij ▸ Nat.gcd_dvd_left _ _
    have hdvd_j : 3 ∣ (H j).index := hgcd i j hij ▸ Nat.gcd_dvd_right _ _
    have hi : (H i).index = 3 * q i := (Nat.mul_div_cancel' hdvd_i).symm
    have hj : (H j).index = 3 * q j := (Nat.mul_div_cancel' hdvd_j).symm
    have h := hgcd i j hij
    rw [hi, hj, Nat.gcd_mul_left] at h
    show Nat.gcd (q i) (q j) = 1
    omega
  have hno_two_even : ∀ i j : Fin 4, i ≠ j → 2 ∣ q i → ¬ (2 ∣ q j) := by
    intro i j hij hi hj
    have hd : 2 ∣ Nat.gcd (q i) (q j) := Nat.dvd_gcd hi hj
    rw [(hqcop i j hij).gcd_eq_one] at hd
    omega
  have hex_e : ∃ e : Fin 4, ∀ i : Fin 4, i ≠ e → ¬ (2 ∣ q i) := by
    by_cases h0 : 2 ∣ q 0
    · exact ⟨0, fun i hi => hno_two_even 0 i hi.symm h0⟩
    · by_cases h1 : 2 ∣ q 1
      · exact ⟨1, fun i hi => hno_two_even 1 i hi.symm h1⟩
      · by_cases h2 : 2 ∣ q 2
        · exact ⟨2, fun i hi => hno_two_even 2 i hi.symm h2⟩
        · refine ⟨3, fun i hi => ?_⟩
          rcases fin4_eq i with rfl | rfl | rfl | rfl
          · exact h0
          · exact h1
          · exact h2
          · exact absurd rfl hi
  obtain ⟨e, he⟩ := hex_e
  let σ : Equiv.Perm (Fin 4) := Equiv.swap e 3
  exact sun_four_normalized (fun i => H (σ i)) (fun i => a (σ i))
    (fun _ _ hij => hdisj (σ.injective.ne hij))
    (fun _ _ hij => hgcd _ _ (σ.injective.ne hij))
    (fun i hi => he (σ i) (by
      have hne : σ i ≠ σ 3 := σ.injective.ne hi
      have hσ3 : σ 3 = e := Equiv.swap_apply_right e 3
      rwa [hσ3] at hne))

theorem solution_aux : OMA.R_mo_316709_R1_H2_R1.H1 := by
  intro G _ _ k hk2 hk4
  have hk : k = 3 ∨ k = 4 := by omega
  rcases hk with rfl | rfl
  · exact sun_three
  · exact sun_four

end OMA.P316709_H1

theorem OMA.solution : OMA.R_mo_316709_R1_H2_R1.H1 := OMA.P316709_H1.solution_aux
