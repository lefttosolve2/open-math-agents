import OMAStatements.S_mo_363258

namespace OMA.P_mo_363258

private lemma smul_sum_fin {R C : Type} [Semiring R] [AddCommMonoid C] [Module R C] (c : R) :
    ∀ (r : ℕ) (f : Fin r → C), c • (∑ a : Fin r, f a) = ∑ a : Fin r, c • f a
  | 0, _ => by simp
  | r + 1, f => by
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, smul_add, smul_sum_fin c r]

private lemma skew_double_sum {C : Type} [AddCommGroup C] :
    ∀ (r : ℕ) (f : Fin r → Fin r → C),
      (∀ a, f a a = 0) →
      (∀ a b, f a b + f b a = 0) →
      (∑ a : Fin r, ∑ b : Fin r, f a b) = 0
  | 0, _, _, _ => by simp
  | r + 1, f, hdiag, hskew => by
    rw [Fin.sum_univ_castSucc]
    have hinner :
        (∑ a : Fin r, ∑ b : Fin (r + 1), f a.castSucc b) =
          (∑ a : Fin r, ∑ b : Fin r, f a.castSucc b.castSucc) +
            ∑ a : Fin r, f a.castSucc (Fin.last r) := by
      simp_rw [Fin.sum_univ_castSucc, Finset.sum_add_distrib]
    rw [hinner, Fin.sum_univ_castSucc, hdiag (Fin.last r), add_zero]
    have hih : (∑ a : Fin r, ∑ b : Fin r, f a.castSucc b.castSucc) = 0 :=
      skew_double_sum r (fun a b => f a.castSucc b.castSucc)
        (fun a => hdiag a.castSucc)
        (fun a b => hskew a.castSucc b.castSucc)
    rw [hih, zero_add, ← Finset.sum_add_distrib]
    have hpair : ∀ a : Fin r, f a.castSucc (Fin.last r) + f (Fin.last r) a.castSucc = 0 :=
      fun a => hskew a.castSucc (Fin.last r)
    simp_rw [hpair, Finset.sum_const_zero]

private lemma kronecker_aux {M C A : Type} [AddCommGroup M] [AddCommGroup C] [AddCommGroup A]
    (d ι : M →+ M) (b j : C →+ C) (pair : C →+ M →+ A)
    (hdb : ∀ c x, pair (b c) x = pair c (d x))
    (hjι : ∀ c x, pair (j c) x = pair c (ι x))
    (c : ℕ → C) (ω : ℕ → M) :
    ∀ m : ℕ,
      (∑ k : Fin (m + 1), pair (b (c k.1) - j (c (k.1 + 1))) (ω k.1)) +
          pair (c (m + 1)) (ι (ω m)) =
        ∑ k : Fin (m + 1), pair (c k.1)
          (match k.1 with | 0 => d (ω 0) | k' + 1 => d (ω (k' + 1)) - ι (ω k'))
  | 0 => by
    have hl : (∑ k : Fin 1, pair (b (c k.1) - j (c (k.1 + 1))) (ω k.1)) =
        pair (b (c 0) - j (c 1)) (ω 0) := Fin.sum_univ_one _
    have hr : (∑ k : Fin 1, pair (c k.1)
        (match k.1 with | 0 => d (ω 0) | k' + 1 => d (ω (k' + 1)) - ι (ω k'))) =
        pair (c 0) (d (ω 0)) := Fin.sum_univ_one _
    rw [hl, hr, map_sub, AddMonoidHom.sub_apply, hdb, hjι, sub_add_cancel]
  | m + 1 => by
    have hl : (∑ k : Fin (m + 2), pair (b (c k.1) - j (c (k.1 + 1))) (ω k.1)) =
        (∑ k : Fin (m + 1), pair (b (c k.1) - j (c (k.1 + 1))) (ω k.1)) +
          pair (b (c (m + 1)) - j (c (m + 2))) (ω (m + 1)) :=
      Fin.sum_univ_castSucc _
    have hr : (∑ k : Fin (m + 2), pair (c k.1)
        (match k.1 with | 0 => d (ω 0) | k' + 1 => d (ω (k' + 1)) - ι (ω k'))) =
        (∑ k : Fin (m + 1), pair (c k.1)
          (match k.1 with | 0 => d (ω 0) | k' + 1 => d (ω (k' + 1)) - ι (ω k'))) +
          pair (c (m + 1)) (d (ω (m + 1)) - ι (ω m)) :=
      Fin.sum_univ_castSucc _
    rw [hl, hr]
    have hstep :
        pair (b (c (m + 1)) - j (c (m + 2))) (ω (m + 1)) +
          pair (c (m + 2)) (ι (ω (m + 1))) =
        pair (c (m + 1)) (d (ω (m + 1))) := by
      rw [map_sub, AddMonoidHom.sub_apply, hdb, hjι, sub_add_cancel]
    have hih := kronecker_aux d ι b j pair hdb hjι c ω m
    have hrhs :
        pair (c (m + 1)) (ι (ω m)) + pair (c (m + 1)) (d (ω (m + 1)) - ι (ω m)) =
          pair (c (m + 1)) (d (ω (m + 1))) := by
      rw [← map_add, add_sub_cancel]
    rw [add_assoc, hstep, ← hrhs, ← add_assoc, hih]

private lemma part1
    (M C A : Type) [AddCommGroup M] [AddCommGroup C] [AddCommGroup A]
    (d ι : M →+ M) (b j : C →+ C) (pair : C →+ M →+ A)
    (hd2 : ∀ x, d (d x) = 0)
    (hι2 : ∀ x, ι (ι x) = 0)
    (hb2 : ∀ c, b (b c) = 0)
    (hj2 : ∀ c, j (j c) = 0)
    (hdb : ∀ c x, pair (b c) x = pair c (d x))
    (hjι : ∀ c x, pair (j c) x = pair c (ι x)) :
    let d_e : (ℕ → M) → (ℕ → M) := fun ω k =>
      match k with
      | 0 => d (ω 0)
      | k + 1 => d (ω (k + 1)) - ι (ω k)
    let b_BM : (ℕ → C) → (ℕ → C) := fun c k =>
      match k with
      | 0 => b (c 0)
      | k + 1 => b (c (k + 1)) - j (c k)
    let b_ord : (ℕ → C) → (ℕ → C) := fun c k => b (c k) - j (c (k + 1))
    (∀ ω, d_e (d_e ω) 0 = 0 ∧ ∀ k, d_e (d_e ω) (k + 1) = -(d (ι (ω k)) + ι (d (ω k)))) ∧
    (∀ c, b_BM (b_BM c) 0 = 0 ∧ ∀ k, b_BM (b_BM c) (k + 1) = -(b (j (c k)) + j (b (c k)))) ∧
    (∀ c k, b_ord (b_ord c) k = -(b (j (c (k + 1))) + j (b (c (k + 1))))) ∧
    (∀ c x, pair (b (j c) + j (b c)) x = pair c (d (ι x) + ι (d x))) ∧
    (∀ (N : ℕ) (c : ℕ → C) (ω : ℕ → M), c N = 0 →
      (∑ k : Fin N, pair (b_ord c k.1) (ω k.1)) = ∑ k : Fin N, pair (c k.1) (d_e ω k.1)) := by
  intro d_e b_BM b_ord
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ω
    constructor
    · exact hd2 (ω 0)
    · intro k
      cases k with
      | zero =>
        change d (d (ω 1) - ι (ω 0)) - ι (d (ω 0)) = -(d (ι (ω 0)) + ι (d (ω 0)))
        rw [map_sub, hd2, zero_sub, neg_add, sub_eq_add_neg]
      | succ k =>
        change d (d (ω (k + 2)) - ι (ω (k + 1))) - ι (d (ω (k + 1)) - ι (ω k)) =
          -(d (ι (ω (k + 1))) + ι (d (ω (k + 1))))
        rw [map_sub, map_sub, hd2, hι2, zero_sub, sub_zero, neg_add, sub_eq_add_neg]
  · intro c
    constructor
    · exact hb2 (c 0)
    · intro k
      cases k with
      | zero =>
        change b (b (c 1) - j (c 0)) - j (b (c 0)) = -(b (j (c 0)) + j (b (c 0)))
        rw [map_sub, hb2, zero_sub, neg_add, sub_eq_add_neg]
      | succ k =>
        change b (b (c (k + 2)) - j (c (k + 1))) - j (b (c (k + 1)) - j (c k)) =
          -(b (j (c (k + 1))) + j (b (c (k + 1))))
        rw [map_sub, map_sub, hb2, hj2, zero_sub, sub_zero, neg_add, sub_eq_add_neg]
  · intro c k
    change b (b (c k) - j (c (k + 1))) - j (b (c (k + 1)) - j (c (k + 2))) =
      -(b (j (c (k + 1))) + j (b (c (k + 1))))
    rw [map_sub, map_sub, hb2, hj2, zero_sub, sub_zero, neg_add, sub_eq_add_neg]
  · intro c x
    rw [map_add, AddMonoidHom.add_apply, hdb, hjι, hjι, hdb, map_add, add_comm]
  · intro N c ω hcN
    cases N with
    | zero => simp
    | succ m =>
      have h := kronecker_aux d ι b j pair hdb hjι c ω m
      rw [hcN, map_zero, AddMonoidHom.zero_apply, add_zero] at h
      exact h

private lemma part2
    (R C : Type) [CommRing R] [AddCommGroup C] [Module R C]
    (r : ℕ) (b : C →ₗ[R] C) (j : Fin r → (C →ₗ[R] C)) (u : Fin r → R)
    (hb2 : ∀ x, b (b x) = 0)
    (hj2 : ∀ a x, j a (j a x) = 0)
    (hjskew : ∀ a b' x, j a (j b' x) + j b' (j a x) = 0) :
    let b_e : C → C := fun x => b x - ∑ a : Fin r, u a • j a x
    ∀ x, b_e (b_e x) = -∑ a : Fin r, u a • (b (j a x) + j a (b x)) := by
  intro b_e x
  change b (b x - ∑ a : Fin r, u a • j a x) -
      ∑ a : Fin r, u a • j a (b x - ∑ b' : Fin r, u b' • j b' x) =
    -∑ a : Fin r, u a • (b (j a x) + j a (b x))
  rw [map_sub, hb2, zero_sub, map_sum]
  simp_rw [map_smul, map_sub, map_sum, map_smul, smul_sub, Finset.sum_sub_distrib,
    smul_sum_fin]
  have hdbl : (∑ a : Fin r, ∑ b' : Fin r, u a • u b' • j a (j b' x)) = 0 := by
    apply skew_double_sum r (fun a b' => u a • u b' • j a (j b' x))
    · intro a
      rw [hj2, smul_zero, smul_zero]
    · intro a b'
      rw [← mul_smul, ← mul_smul, mul_comm (u b') (u a), ← smul_add, hjskew, smul_zero]
  rw [hdbl, sub_zero, sub_eq_add_neg, ← neg_add, ← Finset.sum_add_distrib]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_add]

private lemma part3 :
    let bS : (Fin 4 → ℤ) → (Fin 4 → ℤ) := fun v i =>
      match i.1 with
      | 0 => v 2
      | 1 => -v 2
      | _ => 0
    let jS : (Fin 4 → ℤ) → (Fin 4 → ℤ) := fun v i =>
      match i.1 with
      | 3 => v 2
      | _ => 0
    let b_eS : (ℕ → (Fin 4 → ℤ)) → (ℕ → (Fin 4 → ℤ)) := fun c k i =>
      match k with
      | 0 => bS (c 0) i
      | k + 1 => bS (c (k + 1)) i - jS (c k) i
    let N0 : Fin 4 → ℤ := fun i => if i = 0 then 1 else 0
    let S0 : Fin 4 → ℤ := fun i => if i = 1 then 1 else 0
    let e0 : Fin 4 → ℤ := fun i => if i = 2 then 1 else 0
    let σ0 : Fin 4 → ℤ := fun i => if i = 3 then 1 else 0
    (∀ v, bS (bS v) = 0) ∧
    (∀ v, jS (jS v) = 0) ∧
    (∀ v i, bS (jS v) i + jS (bS v) i = 0) ∧
    (∀ c, b_eS (b_eS c) = 0) ∧
    (let eConst : ℕ → (Fin 4 → ℤ) := fun k => if k = 0 then e0 else 0
     b_eS eConst 0 = N0 - S0 ∧
     b_eS eConst 1 = -σ0 ∧
     ∀ k, b_eS eConst (k + 2) = 0) ∧
    (∀ z, b_eS z = 0 → ∀ k, z k 2 = 0 ∧ bS (z k) = 0) ∧
    (∀ z, b_eS z = 0 →
      ∃ z' w,
        b_eS z' = 0 ∧
        (∀ k, z' k 1 = 0 ∧ z' k 2 = 0) ∧
        (∀ k i, z' k i = z k i + b_eS w k i) ∧
        (∀ K, (∀ k, K ≤ k → z k = 0) → ∀ k, K + 1 ≤ k → z' k = 0)) ∧
    (∀ (z₁ z₂ w : ℕ → (Fin 4 → ℤ)),
      (∀ k, z₁ k 1 = 0 ∧ z₁ k 2 = 0) →
      (∀ k, z₂ k 1 = 0 ∧ z₂ k 2 = 0) →
      (∀ k i, z₁ k i - z₂ k i = b_eS w k i) →
      z₁ = z₂) := by
  intro bS jS b_eS N0 S0 e0 σ0
  have hb2 : ∀ v, bS (bS v) = 0 := by
    intro v; funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  have hj2 : ∀ v, jS (jS v) = 0 := by
    intro v; funext i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  have hL0 : ∀ v i, bS (jS v) i + jS (bS v) i = 0 := by
    intro v i
    match i with
    | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  have hbe2 : ∀ c, b_eS (b_eS c) = 0 := by
    intro c; funext k i
    cases k with
    | zero =>
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
    | succ k =>
      cases k with
      | zero =>
        match i with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
      | succ k =>
        match i with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  have hloc :
      let eConst : ℕ → (Fin 4 → ℤ) := fun k => if k = 0 then e0 else 0
      b_eS eConst 0 = N0 - S0 ∧
      b_eS eConst 1 = -σ0 ∧
      ∀ k, b_eS eConst (k + 2) = 0 := by
    refine ⟨?_, ?_, ?_⟩
    · funext i
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
    · funext i
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
    · intro k; funext i
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  have hcyc : ∀ z, b_eS z = 0 → ∀ k, z k 2 = 0 ∧ bS (z k) = 0 := by
    intro z hz k
    have hz0 : b_eS z k 0 = 0 := congrFun (congrFun hz k) 0
    have hz2 : z k 2 = 0 := by
      cases k with
      | zero => exact hz0
      | succ k =>
        simp [b_eS, bS, jS] at hz0
        exact hz0
    refine ⟨hz2, ?_⟩
    funext i
    match i with
    | ⟨0, _⟩ => exact hz2
    | ⟨1, _⟩ => simp [bS, hz2]
    | ⟨2, _⟩ | ⟨3, _⟩ => rfl
  have hex : ∀ z, b_eS z = 0 →
      ∃ z' w,
        b_eS z' = 0 ∧
        (∀ k, z' k 1 = 0 ∧ z' k 2 = 0) ∧
        (∀ k i, z' k i = z k i + b_eS w k i) ∧
        (∀ K, (∀ k, K ≤ k → z k = 0) → ∀ k, K + 1 ≤ k → z' k = 0) := by
    intro z hz
    let w : ℕ → (Fin 4 → ℤ) := fun k i => if i = 2 then z k 1 else 0
    let z' : ℕ → (Fin 4 → ℤ) := fun k i => z k i + b_eS w k i
    refine ⟨z', w, ?_, ?_, fun _ _ => rfl, ?_⟩
    · funext k i
      cases k with
      | zero =>
        have hz0 := (hcyc z hz 0).1
        match i with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ => simp [b_eS, bS, z', w, hz0]
      | succ k =>
        have hzk := (hcyc z hz k).1
        have hzk1 := (hcyc z hz (k + 1)).1
        match i with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
          cases k with
          | zero => simp [b_eS, bS, jS, z', w, hzk, hzk1]
          | succ k => simp [b_eS, bS, jS, z', w, hzk, hzk1]
    · intro k
      have hzk := (hcyc z hz k).1
      constructor
      · cases k with
        | zero => simp [z', b_eS, bS, w]
        | succ k => simp [z', b_eS, bS, jS, w]
      · cases k with
        | zero => simp [z', b_eS, bS, w, hzk]
        | succ k => simp [z', b_eS, bS, jS, w, hzk]
    · intro K hK k hk
      funext i
      have hzk : z k = 0 := hK k (by omega)
      cases k with
      | zero => omega
      | succ k' =>
        have hzk' : z k' = 0 := hK k' (by omega)
        match i with
        | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
          simp [z', b_eS, bS, jS, w, hzk, hzk']
  have huniq : ∀ (z₁ z₂ w : ℕ → (Fin 4 → ℤ)),
      (∀ k, z₁ k 1 = 0 ∧ z₁ k 2 = 0) →
      (∀ k, z₂ k 1 = 0 ∧ z₂ k 2 = 0) →
      (∀ k i, z₁ k i - z₂ k i = b_eS w k i) →
      z₁ = z₂ := by
    intro z₁ z₂ w hz₁ hz₂ hdiff
    have hw2 : ∀ k, w k 2 = 0 := by
      intro k
      have h1 := hdiff k 1
      have ha := (hz₁ k).1
      have hb := (hz₂ k).1
      cases k with
      | zero =>
        simp [b_eS, bS, ha, hb] at h1
        exact h1
      | succ k =>
        simp [b_eS, bS, jS, ha, hb] at h1
        exact h1
    funext k i
    have hi := hdiff k i
    cases k with
    | zero =>
      have hw := hw2 0
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
        simp [b_eS, bS, hw] at hi
        exact sub_eq_zero.mp hi
    | succ k =>
      have hw := hw2 (k + 1)
      have hw' := hw2 k
      match i with
      | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ =>
        simp [b_eS, bS, jS, hw, hw'] at hi
        exact sub_eq_zero.mp hi
  exact ⟨hb2, hj2, hL0, hbe2, hloc, hcyc, hex, huniq⟩

end OMA.P_mo_363258

theorem OMA.solution : type_of% @OMA.S_mo_363258.main :=
  ⟨OMA.P_mo_363258.part1, OMA.P_mo_363258.part2, OMA.P_mo_363258.part3⟩
