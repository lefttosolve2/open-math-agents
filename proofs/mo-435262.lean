import OMAStatements.S_mo_435262

namespace OMA.S_mo_435262

noncomputable section

/-! ### Part 1: Generic Chevalley Lie algebra, semilinear twist, and ideal uniqueness -/

private lemma my_mul_sum {ι : Type*} {K : Type*} [CommRing K]
    (s : Finset ι) (f : ι → K) (a : K) :
    a * ∑ i ∈ s, f i = ∑ i ∈ s, a * f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.sum_insert hx, mul_add, ih, Finset.sum_insert hx]

private lemma my_sum_mul {ι : Type*} {K : Type*} [CommRing K]
    (s : Finset ι) (f : ι → K) (a : K) :
    (∑ i ∈ s, f i) * a = ∑ i ∈ s, f i * a := by
  rw [mul_comm, my_mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

private lemma my_fin4_sum {K : Type*} [AddCommMonoid K] (f : Fin 4 → K) :
    (∑ c : Fin 4, f c) = f 0 + f 1 + f 2 + f 3 := by
  have h : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [h]
  simp [add_assoc]

private lemma my_sum_apply {ι α : Type*} {K : Type*} [CommRing K]
    (s : Finset ι) (f : ι → α → K) (a : α) :
    (∑ i ∈ s, f i) a = ∑ i ∈ s, f i a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hx ih =>
    rw [Finset.sum_insert hx, Pi.add_apply, ih, Finset.sum_insert hx]

/-- Standard basis vector `e_i` in `Fin n → K`. -/
private def basis (K : Type*) [CommRing K] {n : ℕ} (i : Fin n) : Fin n → K :=
  fun k => if k = i then 1 else 0

private lemma basis_apply_self (K : Type*) [CommRing K] {n : ℕ} (i : Fin n) :
    basis K i i = 1 := by
  simp [basis]

private lemma basis_apply_ne (K : Type*) [CommRing K] {n : ℕ} {i j : Fin n} (h : j ≠ i) :
    basis K i j = 0 := by
  simp [basis, h]

private lemma chevalleyBracket_add_left (p n : ℕ) (sc : Fin n → Fin n → Fin n → ZMod p)
    (K : Type*) [CommRing K] [Algebra (ZMod p) K] (x₁ x₂ y : Fin n → K) :
    chevalleyBracket p n sc K (x₁ + x₂) y =
      chevalleyBracket p n sc K x₁ y + chevalleyBracket p n sc K x₂ y := by
  funext k
  simp only [chevalleyBracket, Pi.add_apply, add_mul, Finset.sum_add_distrib]

private lemma chevalleyBracket_smul_left (p n : ℕ) (sc : Fin n → Fin n → Fin n → ZMod p)
    (K : Type*) [CommRing K] [Algebra (ZMod p) K] (c : K) (x y : Fin n → K) :
    chevalleyBracket p n sc K (c • x) y = c • chevalleyBracket p n sc K x y := by
  funext k
  simp only [chevalleyBracket, Pi.smul_apply, smul_eq_mul, my_mul_sum, mul_assoc]

private lemma chevalleyBracket_add_right (p n : ℕ) (sc : Fin n → Fin n → Fin n → ZMod p)
    (K : Type*) [CommRing K] [Algebra (ZMod p) K] (x y₁ y₂ : Fin n → K) :
    chevalleyBracket p n sc K x (y₁ + y₂) =
      chevalleyBracket p n sc K x y₁ + chevalleyBracket p n sc K x y₂ := by
  funext k
  simp only [chevalleyBracket, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

private lemma chevalleyBracket_smul_right (p n : ℕ) (sc : Fin n → Fin n → Fin n → ZMod p)
    (K : Type*) [CommRing K] [Algebra (ZMod p) K] (c : K) (x y : Fin n → K) :
    chevalleyBracket p n sc K x (c • y) = c • chevalleyBracket p n sc K x y := by
  funext k
  simp only [chevalleyBracket, Pi.smul_apply, smul_eq_mul, my_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [← mul_assoc (x i) c (y j), mul_comm (x i) c, mul_assoc c (x i), mul_assoc c]

private lemma sum_pair_skew_eq_zero {n : ℕ} {K : Type*} [CommRing K]
    (g : Fin n → Fin n → K)
    (hdiag : ∀ i, g i i = 0)
    (hskew : ∀ i j, g i j + g j i = 0) :
    ∑ i : Fin n, ∑ j : Fin n, g i j = 0 := by
  have h1 : ∑ i : Fin n, ∑ j : Fin n, g i j =
      ∑ p : Fin n × Fin n, g p.1 p.2 := (Fintype.sum_prod_type (fun p : Fin n × Fin n => g p.1 p.2)).symm
  rw [h1]
  have hsplit : ∑ p : Fin n × Fin n, g p.1 p.2 =
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), g p.1 p.2) +
      (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2), g p.1 p.2) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit]
  have hsplit2 :
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2), g p.1 p.2 =
      (∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)).filter
        (fun p => p.1 = p.2), g p.1 p.2) +
      (∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)).filter
        (fun p => ¬ p.1 = p.2), g p.1 p.2) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  rw [hsplit2]
  have hzero_diag :
      ∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)).filter
        (fun p => p.1 = p.2), g p.1 p.2 = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have heq : p.1 = p.2 := (Finset.mem_filter.mp hp).2
    rw [heq, hdiag]
  rw [hzero_diag, zero_add]
  have hbij :
      ∑ p ∈ (Finset.univ.filter (fun p : Fin n × Fin n => ¬ p.1 < p.2)).filter
        (fun p => ¬ p.1 = p.2), g p.1 p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2), g p.2 p.1 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact lt_of_le_of_ne (not_lt.mp hp.1) (Ne.symm hp.2)
    · intro p₁ _ p₂ _ h
      cases p₁; cases p₂; cases h; rfl
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨not_lt.mpr (le_of_lt hq), ne_of_gt hq⟩
    · intro p _; rfl
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p _ => hskew p.1 p.2

private lemma chevalleyBracket_self (p n : ℕ) (sc : Fin n → Fin n → Fin n → ZMod p)
    (K : Type*) [CommRing K] [Algebra (ZMod p) K]
    (hdiag : ∀ i k, sc i i k = 0)
    (hskew : ∀ i j k, sc i j k + sc j i k = 0)
    (x : Fin n → K) :
    chevalleyBracket p n sc K x x = 0 := by
  funext k
  simp only [chevalleyBracket, Pi.zero_apply]
  refine sum_pair_skew_eq_zero (fun i j => x i * x j * algebraMap (ZMod p) K (sc i j k)) ?_ ?_
  · intro i
    rw [hdiag i k, map_zero, mul_zero]
  · intro i j
    have hmul : x j * x i = x i * x j := mul_comm _ _
    rw [hmul, ← mul_add, ← map_add, hskew i j k, map_zero, mul_zero]

private lemma chevalleyBracket_jacobi (p n : ℕ) (sc : Fin n → Fin n → Fin n → ZMod p)
    (K : Type*) [CommRing K] [Algebra (ZMod p) K]
    (hjac : ∀ i j l m,
      (∑ r : Fin n, sc i r m * sc j l r) +
      (∑ r : Fin n, sc j r m * sc l i r) +
      (∑ r : Fin n, sc l r m * sc i j r) = 0)
    (x y z : Fin n → K) :
    chevalleyBracket p n sc K x (chevalleyBracket p n sc K y z) +
    chevalleyBracket p n sc K y (chevalleyBracket p n sc K z x) +
    chevalleyBracket p n sc K z (chevalleyBracket p n sc K x y) = 0 := by
  funext m
  simp only [chevalleyBracket, Pi.add_apply, Pi.zero_apply]
  have hmul5 : ∀ (a b c d e : K), a * (b * c * d) * e = a * b * c * (e * d) := by
    intro a b c d e
    rw [← mul_assoc a (b * c) d, mul_assoc (a * (b * c)) d e, mul_comm d e, mul_assoc a b c]
  have hT1 :
      ∑ i : Fin n, ∑ r : Fin n,
        x i * (∑ j : Fin n, ∑ l : Fin n, y j * z l * algebraMap (ZMod p) K (sc j l r)) *
          algebraMap (ZMod p) K (sc i r m) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        x i * y j * z l * algebraMap (ZMod p) K (∑ r : Fin n, sc i r m * sc j l r) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp_rw [my_mul_sum, my_sum_mul, map_sum, map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [my_mul_sum]
    refine Finset.sum_congr rfl fun r _ => hmul5 _ _ _ _ _
  have hT2 :
      ∑ j : Fin n, ∑ r : Fin n,
        y j * (∑ l : Fin n, ∑ i : Fin n, z l * x i * algebraMap (ZMod p) K (sc l i r)) *
          algebraMap (ZMod p) K (sc j r m) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        x i * y j * z l * algebraMap (ZMod p) K (∑ r : Fin n, sc j r m * sc l i r) := by
    have hstep :
        ∑ j : Fin n, ∑ r : Fin n,
          y j * (∑ l : Fin n, ∑ i : Fin n, z l * x i * algebraMap (ZMod p) K (sc l i r)) *
            algebraMap (ZMod p) K (sc j r m) =
        ∑ j : Fin n, ∑ l : Fin n, ∑ i : Fin n,
          x i * y j * z l * algebraMap (ZMod p) K (∑ r : Fin n, sc j r m * sc l i r) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      simp_rw [my_mul_sum, my_sum_mul, map_sum, map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [my_mul_sum]
      refine Finset.sum_congr rfl fun r _ => by
        rw [hmul5]
        congr 1
        rw [mul_comm (y j) (z l), mul_assoc (z l) (y j) (x i), mul_comm (z l),
            mul_comm (y j) (x i)]
    rw [hstep]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hT3 :
      ∑ l : Fin n, ∑ r : Fin n,
        z l * (∑ i : Fin n, ∑ j : Fin n, x i * y j * algebraMap (ZMod p) K (sc i j r)) *
          algebraMap (ZMod p) K (sc l r m) =
      ∑ i : Fin n, ∑ j : Fin n, ∑ l : Fin n,
        x i * y j * z l * algebraMap (ZMod p) K (∑ r : Fin n, sc l r m * sc i j r) := by
    have hstep :
        ∑ l : Fin n, ∑ r : Fin n,
          z l * (∑ i : Fin n, ∑ j : Fin n, x i * y j * algebraMap (ZMod p) K (sc i j r)) *
            algebraMap (ZMod p) K (sc l r m) =
        ∑ l : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          x i * y j * z l * algebraMap (ZMod p) K (∑ r : Fin n, sc l r m * sc i j r) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      simp_rw [my_mul_sum, my_sum_mul, map_sum, map_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [my_mul_sum]
      refine Finset.sum_congr rfl fun r _ => by
        rw [hmul5]
        congr 1
        rw [mul_assoc (z l) (x i) (y j), mul_comm (z l)]
    rw [hstep, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
  rw [hT1, hT2, hT3]
  simp_rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun l _ => ?_
  rw [← mul_add, ← mul_add, ← map_add, ← map_add, hjac i j l m, map_zero, mul_zero]

private lemma chevalleyBracket_isLieBracket (p n : ℕ) (sc : Fin n → Fin n → Fin n → ZMod p)
    (K : Type*) [CommRing K] [Algebra (ZMod p) K]
    (hdiag : ∀ i k, sc i i k = 0)
    (hskew : ∀ i j k, sc i j k + sc j i k = 0)
    (hjac : ∀ i j l m,
      (∑ r : Fin n, sc i r m * sc j l r) +
      (∑ r : Fin n, sc j r m * sc l i r) +
      (∑ r : Fin n, sc l r m * sc i j r) = 0) :
    IsLieBracket K (chevalleyBracket p n sc K) :=
  ⟨chevalleyBracket_add_left p n sc K,
   chevalleyBracket_smul_left p n sc K,
   chevalleyBracket_add_right p n sc K,
   chevalleyBracket_smul_right p n sc K,
   chevalleyBracket_self p n sc K hdiag hskew,
   chevalleyBracket_jacobi p n sc K hjac⟩

private lemma chevalleyBracket_basis (p n : ℕ) (sc : Fin n → Fin n → Fin n → ZMod p)
    (K : Type*) [CommRing K] [Algebra (ZMod p) K] (i j k : Fin n) :
    chevalleyBracket p n sc K (basis K i) (basis K j) k = algebraMap (ZMod p) K (sc i j k) := by
  simp only [chevalleyBracket, basis]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma chevalleyBracket_basis_left (p n : ℕ) (sc : Fin n → Fin n → Fin n → ZMod p)
    (K : Type*) [CommRing K] [Algebra (ZMod p) K] (i : Fin n) (y : Fin n → K) (k : Fin n) :
    chevalleyBracket p n sc K (basis K i) y k =
      ∑ j : Fin n, y j * algebraMap (ZMod p) K (sc i j k) := by
  simp only [chevalleyBracket, basis]
  rw [Finset.sum_eq_single i]
  · simp
  · intro a _ ha
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [ha]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma chevalleyBracket_basis_right (p n : ℕ) (sc : Fin n → Fin n → Fin n → ZMod p)
    (K : Type*) [CommRing K] [Algebra (ZMod p) K] (x : Fin n → K) (j k : Fin n) :
    chevalleyBracket p n sc K x (basis K j) k =
      ∑ i : Fin n, x i * algebraMap (ZMod p) K (sc i j k) := by
  simp only [chevalleyBracket, basis]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j]
  · simp
  · intro b _ hb; simp [hb]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Generic Lie-endomorphism lemma for a partial-bijection linear map
`f x k = match src k with | some (a, s) => x a * s | none => 0`. -/
private lemma isLieEndo_of_partialBijection (p n : ℕ)
    (sc : Fin n → Fin n → Fin n → ZMod p)
    (K : Type*) [CommRing K] [Algebra (ZMod p) K]
    (f : (Fin n → K) → (Fin n → K))
    (src : Fin n → Option (Fin n × ZMod p))
    (dst : Fin n → Option (Fin n × ZMod p))
    (hf : ∀ x k, f x k = match src k with
      | some (a, s) => x a * algebraMap (ZMod p) K s
      | none => 0)
    (hinv1 : ∀ k a s, src k = some (a, s) → dst a = some (k, s))
    (hinv2 : ∀ a k s, dst a = some (k, s) → src k = some (a, s))
    (hsc : ∀ i j m,
      (match src m with | some (r, s) => sc i j r * s | none => 0) =
      match dst i, dst j with
      | some (a, sa), some (b, sb) => sa * sb * sc a b m
      | _, _ => 0) :
    IsLieEndo K (chevalleyBracket p n sc K) f := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y; funext k; rw [hf, Pi.add_apply, hf, hf]
    cases src k with
    | none => simp
    | some p => rcases p with ⟨a, s⟩; simp [add_mul]
  · intro c x; funext k; rw [hf, Pi.smul_apply, smul_eq_mul, hf]
    cases src k with
    | none => simp
    | some p => rcases p with ⟨a, s⟩; simp [mul_assoc]
  · intro x y; funext m
    rw [hf]
    have hL :
        (match src m with
         | some (r, s) => chevalleyBracket p n sc K x y r * algebraMap (ZMod p) K s
         | none => 0) =
        ∑ i : Fin n, ∑ j : Fin n,
          x i * y j * algebraMap (ZMod p) K
            (match src m with | some (r, s) => sc i j r * s | none => 0) := by
      cases src m with
      | none => simp
      | some p =>
        rcases p with ⟨r, s⟩
        simp only [chevalleyBracket, my_sum_mul, map_mul, mul_assoc]
    rw [hL]
    have hR :
        chevalleyBracket p n sc K (f x) (f y) m =
        ∑ i : Fin n, ∑ j : Fin n,
          x i * y j * algebraMap (ZMod p) K
            (match dst i, dst j with
             | some (a, sa), some (b, sb) => sa * sb * sc a b m
             | _, _ => 0) := by
      simp only [chevalleyBracket]
      have hterm : ∀ (g : Fin n → K) (w : Fin n → K),
          ∑ a : Fin n, f g a * w a =
          ∑ i : Fin n, g i * match dst i with
            | some (a, sa) => algebraMap (ZMod p) K sa * w a
            | none => 0 := by
        intro g w
        have h1 : ∑ a : Fin n, f g a * w a =
            ∑ a : Fin n, ∑ i : Fin n,
              g i * (match src a with
                | some (i₀, sa) => if i₀ = i then algebraMap (ZMod p) K sa * w a else 0
                | none => 0) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [hf]
          cases src a with
          | none => simp
          | some p =>
            rcases p with ⟨i₀, sa⟩
            rw [Finset.sum_eq_single i₀]
            · simp [mul_assoc]
            · intro i _ hi; simp [Ne.symm hi]
            · intro h; exact absurd (Finset.mem_univ i₀) h
        rw [h1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← my_mul_sum]
        congr 1
        cases hd : dst i with
        | none =>
          refine Finset.sum_eq_zero fun a _ => ?_
          cases hs : src a with
          | none => rfl
          | some p =>
            rcases p with ⟨i₀, sa⟩
            dsimp only
            split_ifs with heq
            · subst heq; have := hinv1 a i₀ sa hs; rw [hd] at this; cases this
            · rfl
        | some p =>
          rcases p with ⟨a₀, sa₀⟩
          have hs₀ : src a₀ = some (i, sa₀) := hinv2 i a₀ sa₀ hd
          rw [Finset.sum_eq_single a₀]
          · simp [hs₀]
          · intro a _ ha
            cases hs : src a with
            | none => rfl
            | some q =>
              rcases q with ⟨i₀, sa⟩
              dsimp only
              split_ifs with heq
              · subst heq
                have := hinv1 a i₀ sa hs
                rw [hd] at this
                injection this with hpair
                exact absurd (congrArg Prod.fst hpair).symm ha
              · rfl
          · intro h; exact absurd (Finset.mem_univ a₀) h
      have hfac : (∑ i : Fin n, ∑ j : Fin n, f x i * f y j * algebraMap (ZMod p) K (sc i j m)) =
          ∑ a : Fin n, f x a * ∑ b : Fin n, f y b * algebraMap (ZMod p) K (sc a b m) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [my_mul_sum]
        refine Finset.sum_congr rfl fun b _ => mul_assoc _ _ _
      rw [hfac, hterm x (fun a => ∑ b : Fin n, f y b * algebraMap (ZMod p) K (sc a b m))]
      refine Finset.sum_congr rfl fun i _ => ?_
      cases hd_i : dst i with
      | none => simp
      | some pi =>
        rcases pi with ⟨a, sa⟩
        dsimp only
        rw [← mul_assoc (x i) (algebraMap (ZMod p) K sa),
            mul_comm (x i) (algebraMap (ZMod p) K sa),
            mul_assoc (algebraMap (ZMod p) K sa),
            hterm y (fun b => algebraMap (ZMod p) K (sc a b m)),
            my_mul_sum, my_mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases hd_j : dst j with
        | none => simp
        | some pj =>
          rcases pj with ⟨b, sb⟩
          simp only [map_mul]
          rw [← mul_assoc (algebraMap (ZMod p) K sa), mul_comm (algebraMap (ZMod p) K sa) (x i),
              mul_assoc (x i), mul_left_comm (algebraMap (ZMod p) K sa) (y j),
              ← mul_assoc (x i) (y j), ← mul_assoc (algebraMap (ZMod p) K sa)]
    rw [hR]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hsc i j m]

private lemma eq_sum_smul_basis {n : ℕ} {K : Type*} [CommRing K] (x : Fin n → K) :
    x = ∑ i : Fin n, x i • basis K i := by
  funext k
  rw [my_sum_apply]
  rw [Finset.sum_eq_single k]
  · simp [basis]
  · intro i _ hi
    simp [basis, Ne.symm hi]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma subIdeal_sum_mem {n : ℕ} {K : Type*} [CommRing K]
    {br : (Fin n → K) → (Fin n → K) → (Fin n → K)} {S J : Set (Fin n → K)}
    (hJ : IsSubIdeal K br S J) {ι : Type*} (s : Finset ι) (f : ι → Fin n → K)
    (hf : ∀ i ∈ s, f i ∈ J) :
    (∑ i ∈ s, f i) ∈ J := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hJ.2.1
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact hJ.2.2.1 _ (hf a (Finset.mem_insert_self a t)) _
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

/-- Generic semilinear twist fixed-point vanishing from `(dσ)² = 0` and ring-automorphism commutation. -/
private lemma semilinear_fixed_eq_zero {n : ℕ} {K : Type*} [CommRing K]
    (dσ : (Fin n → K) → (Fin n → K))
    (hsq : ∀ x, dσ (dσ x) = 0)
    (hcomm : ∀ (θ : K ≃+* K) (x : Fin n → K),
      dσ (fun i => θ (x i)) = fun i => θ (dσ x i))
    (θ : K ≃+* K) (x : Fin n → K)
    (hfix : dσ (fun i => θ (x i)) = x) : x = 0 := by
  have hd : dσ x = 0 := by
    rw [← hfix, hsq]
  rw [← hfix, hcomm, hd]
  funext i
  exact map_zero θ

/-- Antisymmetry from `IsLieBracket`. -/
private lemma lie_antisymm {n : ℕ} {K : Type*} [CommRing K]
    {br : (Fin n → K) → (Fin n → K) → (Fin n → K)}
    (hbr : IsLieBracket K br) (x y : Fin n → K) :
    br x y = - br y x := by
  have h1 : br (x + y) (x + y) = 0 := hbr.2.2.2.2.1 (x + y)
  rw [hbr.1, hbr.2.2.1, hbr.2.2.1, hbr.2.2.2.2.1 x, hbr.2.2.2.2.1 y, zero_add, add_zero] at h1
  exact eq_neg_of_add_eq_zero_left h1

/-- Generic ideal uniqueness and automorphism invariance from simplicity of `I_S`,
`ker dσ = im dσ = I_S`, and trivial centralizer `C_g(I_S) = 0`. -/
private lemma ideal_unique_and_aut_invariant {n : ℕ} {K : Type*} [CommRing K]
    {br : (Fin n → K) → (Fin n → K) → (Fin n → K)}
    {dσ : (Fin n → K) → (Fin n → K)}
    {I_S : Set (Fin n → K)}
    (hbr : IsLieBracket K br)
    (hendo : IsLieEndo K br dσ)
    (hker : {x | dσ x = 0} = I_S)
    (him : Set.range dσ = I_S)
    (hI_ideal : IsLieIdeal K br I_S)
    (hI_simple : ∀ J, IsSubIdeal K br I_S J → J = {0} ∨ J = I_S)
    (hcent : ∀ x, (∀ y ∈ I_S, br x y = 0) → x = 0)
    (hI_nonempty : ∃ x ∈ I_S, x ≠ 0)
    (hI_proper : ∃ x, x ∉ I_S) :
    (∀ J, IsLieIdeal K br J → J = {0} ∨ J = I_S ∨ J = Set.univ) ∧
    (∀ φ, IsLieAut K br φ → ∀ x, x ∈ I_S ↔ φ x ∈ I_S) := by
  have huniq : ∀ J, IsLieIdeal K br J → J = {0} ∨ J = I_S ∨ J = Set.univ := by
    intro J hJ
    have hJI_sub : IsSubIdeal K br I_S (J ∩ I_S) := by
      refine ⟨Set.inter_subset_right, ⟨hJ.2.1, hI_ideal.2.1⟩, ?_, ?_, ?_⟩
      · intro x hx y hy
        exact ⟨hJ.2.2.1 x hx.1 y hy.1, hI_ideal.2.2.1 x hx.2 y hy.2⟩
      · intro c x hx
        exact ⟨hJ.2.2.2.1 c x hx.1, hI_ideal.2.2.2.1 c x hx.2⟩
      · intro x _ y hy
        exact ⟨hJ.2.2.2.2 x trivial y hy.1, hI_ideal.2.2.2.2 x trivial y hy.2⟩
    rcases hI_simple (J ∩ I_S) hJI_sub with hzero | hfull
    · left
      ext x
      simp only [Set.mem_singleton_iff]
      constructor
      · intro hx
        refine hcent x fun y hy => ?_
        have h1 : br x y ∈ J := by
          have hba : br y x ∈ J := hJ.2.2.2.2 y trivial x hx
          have hneg : (-1 : K) • br y x ∈ J := hJ.2.2.2.1 (-1) _ hba
          rw [lie_antisymm hbr x y]
          simpa using hneg
        have h2 : br x y ∈ I_S := hI_ideal.2.2.2.2 x trivial y hy
        have h3 : br x y ∈ J ∩ I_S := ⟨h1, h2⟩
        rw [hzero] at h3
        exact h3
      · rintro rfl
        exact hJ.2.1
    · have hIS_sub_J : I_S ⊆ J := by
        intro x hx
        have : x ∈ J ∩ I_S := by rw [hfull]; exact hx
        exact this.1
      have hdJ_sub : IsSubIdeal K br I_S (dσ '' J) := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rintro _ ⟨x, _, rfl⟩
          rw [← him]; exact ⟨x, rfl⟩
        · refine ⟨0, hJ.2.1, ?_⟩
          have h0 := hendo.2.1 0 0
          simpa using h0
        · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
          exact ⟨x + y, hJ.2.2.1 x hx y hy, hendo.1 x y⟩
        · rintro c _ ⟨x, hx, rfl⟩
          exact ⟨c • x, hJ.2.2.2.1 c x hx, hendo.2.1 c x⟩
        · rintro y hy _ ⟨z, hz, rfl⟩
          rw [← him] at hy
          rcases hy with ⟨w, rfl⟩
          exact ⟨br w z, hJ.2.2.2.2 w trivial z hz, hendo.2.2 w z⟩
      rcases hI_simple (dσ '' J) hdJ_sub with hd0 | hdfull
      · right; left
        ext x
        constructor
        · intro hx
          have : dσ x ∈ dσ '' J := ⟨x, hx, rfl⟩
          rw [hd0] at this
          rw [← hker]
          exact this
        · intro hx
          exact hIS_sub_J hx
      · right; right
        ext x
        simp only [Set.mem_univ, iff_true]
        have hdx : dσ x ∈ I_S := by rw [← him]; exact ⟨x, rfl⟩
        rw [← hdfull] at hdx
        rcases hdx with ⟨j, hj, hdj⟩
        have hsub : dσ (x + (-1 : K) • j) = 0 := by
          rw [hendo.1, hendo.2.1, hdj]
          simp
        have hmem : x + (-1 : K) • j ∈ I_S := by
          rw [← hker]; exact hsub
        have hmemJ : x + (-1 : K) • j ∈ J := hIS_sub_J hmem
        have hsum : (x + (-1 : K) • j) + j ∈ J := hJ.2.2.1 _ hmemJ _ hj
        have heq : (x + (-1 : K) • j) + j = x := by
          funext k
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_one_mul, add_assoc,
            neg_add_cancel, add_zero]
        rwa [heq] at hsum
  refine ⟨huniq, ?_⟩
  intro φ hφ
  have hpre_ideal : IsLieIdeal K br (φ ⁻¹' I_S) := by
    refine ⟨Set.subset_univ _, ?_, ?_, ?_, ?_⟩
    · show φ 0 ∈ I_S
      have h0 : φ 0 = 0 := by
        have := hφ.1.2.1 0 0
        simpa using this
      rw [h0]; exact hI_ideal.2.1
    · intro x hx y hy
      show φ (x + y) ∈ I_S
      rw [hφ.1.1]; exact hI_ideal.2.2.1 _ hx _ hy
    · intro c x hx
      show φ (c • x) ∈ I_S
      rw [hφ.1.2.1]; exact hI_ideal.2.2.2.1 c _ hx
    · intro x _ y hy
      show φ (br x y) ∈ I_S
      rw [hφ.1.2.2]; exact hI_ideal.2.2.2.2 _ trivial _ hy
  rcases huniq (φ ⁻¹' I_S) hpre_ideal with hzero | hsame | huniv
  · exfalso
    rcases hI_nonempty with ⟨y, hyI, hyne⟩
    rcases hφ.2.2 y with ⟨x, hxy⟩
    have hxmem : x ∈ φ ⁻¹' I_S := by show φ x ∈ I_S; rw [hxy]; exact hyI
    rw [hzero] at hxmem
    have hx0 : x = 0 := hxmem
    have h0 : φ 0 = 0 := by
      have := hφ.1.2.1 0 0
      simpa using this
    rw [hx0, h0] at hxy
    exact hyne hxy.symm
  · intro x
    have : x ∈ φ ⁻¹' I_S ↔ x ∈ I_S := by rw [hsame]
    exact this.symm
  · exfalso
    rcases hI_proper with ⟨y, hyI⟩
    rcases hφ.2.2 y with ⟨x, hxy⟩
    have hxmem : x ∈ φ ⁻¹' I_S := by rw [huniv]; trivial
    have : φ x ∈ I_S := hxmem
    rw [hxy] at this
    exact hyI this

/-! ### Part 2: Type B₂ in characteristic 2 (dim 10 = 5 + 5) -/

private lemma b2SC_diag : ∀ i k : Fin 10, b2SC i i k = 0 := by decide

private lemma b2SC_skew : ∀ i j k : Fin 10, b2SC i j k + b2SC j i k = 0 := by decide

private def b2SCFast (i j : Fin 10) : List (Fin 10) :=
  match i.1, j.1 with
  | 0, 1 => [9] | 1, 0 => [9]
  | 2, 3 => [9] | 3, 2 => [9]
  | 4, 5 => [8] | 5, 4 => [8]
  | 6, 7 => [8, 9] | 7, 6 => [8, 9]
  | 0, 5 => [2] | 5, 0 => [2]
  | 0, 7 => [3] | 7, 0 => [3]
  | 1, 4 => [3] | 4, 1 => [3]
  | 1, 6 => [2] | 6, 1 => [2]
  | 2, 4 => [0] | 4, 2 => [0]
  | 2, 7 => [1] | 7, 2 => [1]
  | 3, 5 => [1] | 5, 3 => [1]
  | 3, 6 => [0] | 6, 3 => [0]
  | 0, 8 => [0] | 8, 0 => [0]
  | 1, 8 => [1] | 8, 1 => [1]
  | 2, 8 => [2] | 8, 2 => [2]
  | 3, 8 => [3] | 8, 3 => [3]
  | _, _ => []

private lemma b2SC_eq_fast : ∀ i j k : Fin 10,
    b2SC i j k = if k ∈ b2SCFast i j then 1 else 0 := by decide

private lemma b2SC_sum_fast (i j : Fin 10) (f : Fin 10 → ZMod 2) :
    (∑ r : Fin 10, f r * b2SC i j r) = ((b2SCFast i j).map f).sum := by
  have hnodup : ∀ a b : Fin 10, (b2SCFast a b).Nodup := by decide
  have h1 : (∑ r : Fin 10, f r * b2SC i j r) =
      ∑ r ∈ (b2SCFast i j).toFinset, f r := by
    rw [← Finset.sum_subset (Finset.subset_univ (b2SCFast i j).toFinset)]
    · refine Finset.sum_congr rfl fun r hr => ?_
      rw [b2SC_eq_fast, if_pos (List.mem_toFinset.mp hr), mul_one]
    · intro r _ hr
      rw [b2SC_eq_fast, if_neg (fun h => hr (List.mem_toFinset.mpr h)), mul_zero]
  rw [h1, List.sum_toFinset _ (hnodup i j)]

private def b2JacTriple (i j l : Fin 10) : Bool :=
  let t1 := (b2SCFast j l).flatMap fun r => b2SCFast i r
  let t2 := (b2SCFast l i).flatMap fun r => b2SCFast j r
  let t3 := (b2SCFast i j).flatMap fun r => b2SCFast l r
  let all := t1 ++ t2 ++ t3
  all.all fun x => (all.count x) % 2 == 0

private lemma b2JacTriple_true : ∀ i j l : Fin 10, i < j → j < l → b2JacTriple i j l = true := by
  decide

private lemma b2SC_jacobi_lt (i j l m : Fin 10) (hij : i < j) (hjl : j < l) :
    (∑ r : Fin 10, b2SC i r m * b2SC j l r) +
    (∑ r : Fin 10, b2SC j r m * b2SC l i r) +
    (∑ r : Fin 10, b2SC l r m * b2SC i j r) = 0 := by
  have h3 := b2JacTriple_true i j l hij hjl
  dsimp only [b2JacTriple] at h3
  have hterm : ∀ a b c : Fin 10,
      (∑ r : Fin 10, b2SC a r m * b2SC b c r) =
      (((b2SCFast b c).flatMap fun r => b2SCFast a r).count m : ZMod 2) := by
    intro a b c
    rw [b2SC_sum_fast b c]
    have hnodup : ∀ x y : Fin 10, (b2SCFast x y).Nodup := by decide
    have hcnt : ∀ (L : List (Fin 10)),
        (L.map fun r => b2SC a r m).sum =
        ((L.flatMap fun r => b2SCFast a r).count m : ZMod 2) := by
      intro L
      induction L with
      | nil => simp
      | cons r rs ih =>
        simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.count_append,
          Nat.cast_add, ih]
        congr 1
        rw [b2SC_eq_fast]
        by_cases hm : m ∈ b2SCFast a r
        · rw [if_pos hm, List.Nodup.count (hnodup a r), if_pos hm]; simp
        · rw [if_neg hm, List.count_eq_zero.mpr hm]; simp
    exact hcnt (b2SCFast b c)
  rw [hterm i j l, hterm j l i, hterm l i j]
  set t1 := (b2SCFast j l).flatMap fun r => b2SCFast i r
  set t2 := (b2SCFast l i).flatMap fun r => b2SCFast j r
  set t3 := (b2SCFast i j).flatMap fun r => b2SCFast l r
  have hsum : (t1.count m : ZMod 2) + (t2.count m : ZMod 2) + (t3.count m : ZMod 2) =
      (((t1 ++ t2 ++ t3).count m : ℕ) : ZMod 2) := by
    simp [List.count_append, Nat.cast_add, add_assoc]
  rw [hsum]
  by_cases hm : m ∈ t1 ++ t2 ++ t3
  · have h4 := of_decide_eq_true (List.all_eq_true.mp h3 m hm)
    rw [ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero h4
  · rw [List.count_eq_zero.mpr hm]; simp

private lemma b2SC_jacobi (i j l m : Fin 10) :
    (∑ r : Fin 10, b2SC i r m * b2SC j l r) +
    (∑ r : Fin 10, b2SC j r m * b2SC l i r) +
    (∑ r : Fin 10, b2SC l r m * b2SC i j r) = 0 := by
  have hcyc : ∀ a b c : Fin 10,
      ((∑ r : Fin 10, b2SC a r m * b2SC b c r) +
       (∑ r : Fin 10, b2SC b r m * b2SC c a r) +
       (∑ r : Fin 10, b2SC c r m * b2SC a b r)) =
      ((∑ r : Fin 10, b2SC b r m * b2SC c a r) +
       (∑ r : Fin 10, b2SC c r m * b2SC a b r) +
       (∑ r : Fin 10, b2SC a r m * b2SC b c r)) := by
    intro a b c
    rw [add_assoc, add_comm (∑ r : Fin 10, b2SC a r m * b2SC b c r)]
  have hsymm : ∀ a b : Fin 10, ∀ k : Fin 10, b2SC a b k = b2SC b a k := by
    intro a b k
    have h := b2SC_skew a b k
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    have := congrArg (· + b2SC b a k) h
    simpa [add_assoc, h2] using this
  have hswap : ∀ a b c : Fin 10,
      ((∑ r : Fin 10, b2SC a r m * b2SC b c r) +
       (∑ r : Fin 10, b2SC b r m * b2SC c a r) +
       (∑ r : Fin 10, b2SC c r m * b2SC a b r)) =
      ((∑ r : Fin 10, b2SC b r m * b2SC a c r) +
       (∑ r : Fin 10, b2SC a r m * b2SC c b r) +
       (∑ r : Fin 10, b2SC c r m * b2SC b a r)) := by
    intro a b c
    have h1 : (∑ r : Fin 10, b2SC a r m * b2SC b c r) = ∑ r : Fin 10, b2SC a r m * b2SC c b r :=
      Finset.sum_congr rfl fun r _ => by rw [hsymm b c r]
    have h2 : (∑ r : Fin 10, b2SC b r m * b2SC c a r) = ∑ r : Fin 10, b2SC b r m * b2SC a c r :=
      Finset.sum_congr rfl fun r _ => by rw [hsymm c a r]
    have h3 : (∑ r : Fin 10, b2SC c r m * b2SC a b r) = ∑ r : Fin 10, b2SC c r m * b2SC b a r :=
      Finset.sum_congr rfl fun r _ => by rw [hsymm a b r]
    rw [h1, h2, h3, add_comm (∑ r : Fin 10, b2SC a r m * b2SC c b r)]
  have hdup : ∀ a b : Fin 10,
      (∑ r : Fin 10, b2SC a r m * b2SC a b r) +
      (∑ r : Fin 10, b2SC a r m * b2SC b a r) +
      (∑ r : Fin 10, b2SC b r m * b2SC a a r) = 0 := by
    intro a b
    have h3 : ∑ r : Fin 10, b2SC b r m * b2SC a a r = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [b2SC_diag, mul_zero]
    have h12 : (∑ r : Fin 10, b2SC a r m * b2SC a b r) =
        ∑ r : Fin 10, b2SC a r m * b2SC b a r :=
      Finset.sum_congr rfl fun r _ => by rw [hsymm a b r]
    have h2 : ∀ z : ZMod 2, z + z = 0 := by decide
    rw [h3, add_zero, h12, h2]
  by_cases hij : i = j
  · subst hij; exact hdup i l
  · by_cases hjl : j = l
    · subst hjl; rw [hcyc]; exact hdup j i
    · by_cases hil : i = l
      · subst hil; rw [hcyc, hcyc]; exact hdup i j
      · rcases lt_or_gt_of_ne hij with hij' | hji'
        · rcases lt_or_gt_of_ne hjl with hjl' | hlj'
          · exact b2SC_jacobi_lt i j l m hij' hjl'
          · rcases lt_or_gt_of_ne hil with hil' | hli'
            · rw [hcyc, hcyc, hswap]; exact b2SC_jacobi_lt i l j m hil' hlj'
            · rw [hcyc, hcyc]; exact b2SC_jacobi_lt l i j m hli' hij'
        · rcases lt_or_gt_of_ne hil with hil' | hli'
          · rw [hswap]; exact b2SC_jacobi_lt j i l m hji' hil'
          · rcases lt_or_gt_of_ne hjl with hjl' | hlj'
            · rw [hcyc]; exact b2SC_jacobi_lt j l i m hjl' hli'
            · rw [hswap, hcyc, hcyc]; exact b2SC_jacobi_lt l j i m hlj' hji'

private def dSigmaB2Src (k : Fin 10) : Option (Fin 10 × ZMod 2) :=
  match k.1 with
  | 0 => some (6, 1)
  | 1 => some (7, 1)
  | 2 => some (4, 1)
  | 3 => some (5, 1)
  | 9 => some (8, 1)
  | _ => none

private def dSigmaB2Dst (a : Fin 10) : Option (Fin 10 × ZMod 2) :=
  match a.1 with
  | 6 => some (0, 1)
  | 7 => some (1, 1)
  | 4 => some (2, 1)
  | 5 => some (3, 1)
  | 8 => some (9, 1)
  | _ => none

private lemma dSigmaB2_eq_src (K : Type*) [CommRing K] [Algebra (ZMod 2) K]
    (x : Fin 10 → K) (k : Fin 10) :
    dSigmaB2 K x k = match dSigmaB2Src k with
      | some (a, s) => x a * algebraMap (ZMod 2) K s
      | none => 0 := by
  rcases k with ⟨k, hk⟩
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 =>
    dsimp [dSigmaB2, dSigmaB2Src]; simp; try rfl

private lemma dSigmaB2_inv1 : ∀ k a s, dSigmaB2Src k = some (a, s) → dSigmaB2Dst a = some (k, s) := by
  decide

private lemma dSigmaB2_inv2 : ∀ a k s, dSigmaB2Dst a = some (k, s) → dSigmaB2Src k = some (a, s) := by
  decide

private lemma dSigmaB2_endo_sc : ∀ i j m : Fin 10,
    (match dSigmaB2Src m with | some (r, s) => b2SC i j r * s | none => 0) =
    match dSigmaB2Dst i, dSigmaB2Dst j with
    | some (a, sa), some (b, sb) => sa * sb * b2SC a b m
    | _, _ => 0 := by decide

private lemma dSigmaB2_isLieEndo (K : Type*) [CommRing K] [Algebra (ZMod 2) K] :
    IsLieEndo K (bracketB2 K) (dSigmaB2 K) :=
  isLieEndo_of_partialBijection 2 10 b2SC K (dSigmaB2 K) dSigmaB2Src dSigmaB2Dst
    (by intro x k; rw [dSigmaB2_eq_src K x k]; cases dSigmaB2Src k <;> rfl) dSigmaB2_inv1 dSigmaB2_inv2
    (by intro i j m; have h := dSigmaB2_endo_sc i j m; cases hm : dSigmaB2Src m <;> cases hi : dSigmaB2Dst i <;> cases hj : dSigmaB2Dst j <;> simp only [hm, hi, hj] at h <;> first | rfl | exact h)

private lemma dSigmaB2_sq (K : Type*) [CommRing K] (x : Fin 10 → K) :
    dSigmaB2 K (dSigmaB2 K x) = 0 := by
  funext k; rcases k with ⟨k, hk⟩
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl

private lemma dSigmaB2_ker (K : Type*) [CommRing K] :
    {x | dSigmaB2 K x = 0} = shortIdealB2 K := by
  ext x
  change dSigmaB2 K x = 0 ↔ x 4 = 0 ∧ x 5 = 0 ∧ x 6 = 0 ∧ x 7 = 0 ∧ x 8 = 0
  constructor
  · intro hx
    exact ⟨congrFun hx 2, congrFun hx 3, congrFun hx 0, congrFun hx 1, congrFun hx 9⟩
  · rintro ⟨h4, h5, h6, h7, h8⟩
    funext k; rcases k with ⟨k, hk⟩
    match k with
    | 0 => exact h6
    | 1 => exact h7
    | 2 => exact h4
    | 3 => exact h5
    | 4 | 5 | 6 | 7 | 8 => rfl
    | 9 => exact h8

private lemma dSigmaB2_range (K : Type*) [CommRing K] :
    Set.range (dSigmaB2 K) = shortIdealB2 K := by
  ext y
  change (∃ x, dSigmaB2 K x = y) ↔ y 4 = 0 ∧ y 5 = 0 ∧ y 6 = 0 ∧ y 7 = 0 ∧ y 8 = 0
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h4, h5, h6, h7, h8⟩
    refine ⟨fun i => match i.1 with
      | 4 => y 2 | 5 => y 3 | 6 => y 0 | 7 => y 1 | 8 => y 9 | _ => 0, ?_⟩
    funext k; rcases k with ⟨k, hk⟩
    match k with
    | 0 | 1 | 2 | 3 | 9 => rfl
    | 4 => exact h4.symm
    | 5 => exact h5.symm
    | 6 => exact h6.symm
    | 7 => exact h7.symm
    | 8 => exact h8.symm

private lemma dSigmaB2_comm_aut (K : Type*) [CommRing K] (θ : K ≃+* K) (x : Fin 10 → K) :
    dSigmaB2 K (fun i => θ (x i)) = fun i => θ (dSigmaB2 K x i) := by
  funext k; rcases k with ⟨k, hk⟩
  match k with
  | 0 | 1 | 2 | 3 | 9 => rfl
  | 4 | 5 | 6 | 7 | 8 => exact (map_zero θ).symm

private lemma b2SC_short_ideal : ∀ i j k : Fin 10,
    (j.1 < 4 ∨ j.1 = 9) → (4 ≤ k.1 ∧ k.1 ≤ 8) → b2SC i j k = 0 := by decide

private lemma shortIdealB2_isLieIdeal (K : Type*) [CommRing K] [Algebra (ZMod 2) K] :
    IsLieIdeal K (bracketB2 K) (shortIdealB2 K) := by
  refine ⟨Set.subset_univ _, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_, ?_, ?_⟩
  · rintro x ⟨h4, h5, h6, h7, h8⟩ y ⟨k4, k5, k6, k7, k8⟩
    exact ⟨by simp [h4, k4], by simp [h5, k5], by simp [h6, k6],
           by simp [h7, k7], by simp [h8, k8]⟩
  · rintro c x ⟨h4, h5, h6, h7, h8⟩
    exact ⟨by simp [h4], by simp [h5], by simp [h6], by simp [h7], by simp [h8]⟩
  · rintro x _ y ⟨h4, h5, h6, h7, h8⟩
    have hcoord : ∀ k : Fin 10, 4 ≤ k.1 → k.1 ≤ 8 → bracketB2 K x y k = 0 := by
      intro k hk1 hk2
      simp only [bracketB2, chevalleyBracket]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hj : j.1 < 4 ∨ j.1 = 9
      · rw [b2SC_short_ideal i j k hj ⟨hk1, hk2⟩, map_zero, mul_zero]
      · have hyj : y j = 0 := by
          rcases j with ⟨j, hjlt⟩
          match j with
          | 0 | 1 | 2 | 3 | 9 => exact absurd (by simp) hj
          | 4 => exact h4
          | 5 => exact h5
          | 6 => exact h6
          | 7 => exact h7
          | 8 => exact h8
        simp [hyj]
    exact ⟨hcoord 4 (by omega) (by omega), hcoord 5 (by omega) (by omega),
           hcoord 6 (by omega) (by omega), hcoord 7 (by omega) (by omega),
           hcoord 8 (by omega) (by omega)⟩

private lemma b2SC_short_heisenberg : ∀ i j k : Fin 10,
    (i.1 < 4 ∨ i.1 = 9) → (j.1 < 4 ∨ j.1 = 9) → k.1 ≠ 9 → b2SC i j k = 0 := by decide

private lemma b2SC_short_center : ∀ i k : Fin 10,
    (i.1 < 4 ∨ i.1 = 9) → b2SC i 9 k = 0 := by decide

private lemma b2_all (K : Type) [Field K] [Algebra (ZMod 2) K] :
    IsLieBracket K (bracketB2 K) ∧
    IsLieEndo K (bracketB2 K) (dSigmaB2 K) ∧
    (∀ x, dSigmaB2 K (dSigmaB2 K x) = 0) ∧
    {x | dSigmaB2 K x = 0} = shortIdealB2 K ∧
    Set.range (dSigmaB2 K) = shortIdealB2 K ∧
    (∀ (θ : K ≃+* K) (x : Fin 10 → K), dSigmaB2 K (fun i => θ (x i)) = x → x = 0) ∧
    IsLieIdeal K (bracketB2 K) (shortIdealB2 K) ∧
    (∃ x ∈ shortIdealB2 K, ∃ y ∈ shortIdealB2 K, bracketB2 K x y ≠ 0) ∧
    (∀ x ∈ shortIdealB2 K, ∀ y ∈ shortIdealB2 K, ∀ z ∈ shortIdealB2 K,
      bracketB2 K x (bracketB2 K y z) = 0) := by
  refine ⟨chevalleyBracket_isLieBracket 2 10 b2SC K b2SC_diag b2SC_skew b2SC_jacobi,
          dSigmaB2_isLieEndo K,
          dSigmaB2_sq K,
          dSigmaB2_ker K,
          dSigmaB2_range K,
          fun θ x h => semilinear_fixed_eq_zero (dSigmaB2 K) (dSigmaB2_sq K)
            (dSigmaB2_comm_aut K) θ x h,
          shortIdealB2_isLieIdeal K, ?_, ?_⟩
  · refine ⟨basis K 0, ⟨rfl, rfl, rfl, rfl, rfl⟩, basis K 1, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    intro h
    have h9 := congrFun h 9
    rw [bracketB2, chevalleyBracket_basis] at h9
    have hsc : b2SC 0 1 9 = 1 := by decide
    rw [hsc, map_one] at h9
    exact one_ne_zero h9
  · rintro x ⟨hx4, hx5, hx6, hx7, hx8⟩ y ⟨hy4, hy5, hy6, hy7, hy8⟩ z ⟨hz4, hz5, hz6, hz7, hz8⟩
    have hyz : ∀ r : Fin 10, r.1 ≠ 9 → bracketB2 K y z r = 0 := by
      intro r hr
      simp only [bracketB2, chevalleyBracket]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      by_cases hi : i.1 < 4 ∨ i.1 = 9
      · by_cases hj : j.1 < 4 ∨ j.1 = 9
        · rw [b2SC_short_heisenberg i j r hi hj hr, map_zero, mul_zero]
        · have hzj : z j = 0 := by
            rcases j with ⟨j, hjlt⟩
            match j with
            | 0 | 1 | 2 | 3 | 9 => exact absurd (by simp) hj
            | 4 => exact hz4
            | 5 => exact hz5
            | 6 => exact hz6
            | 7 => exact hz7
            | 8 => exact hz8
          simp [hzj]
      · have hyi : y i = 0 := by
          rcases i with ⟨i, hilt⟩
          match i with
          | 0 | 1 | 2 | 3 | 9 => exact absurd (by simp) hi
          | 4 => exact hy4
          | 5 => exact hy5
          | 6 => exact hy6
          | 7 => exact hy7
          | 8 => exact hy8
        simp [hyi]
    funext k
    change ∑ i : Fin 10, ∑ r : Fin 10,
      x i * bracketB2 K y z r * algebraMap (ZMod 2) K (b2SC i r k) = 0
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun r _ => ?_
    by_cases hr : r.1 = 9
    · have hr9 : r = 9 := Fin.ext hr
      subst hr9
      by_cases hi : i.1 < 4 ∨ i.1 = 9
      · rw [b2SC_short_center i k hi, map_zero, mul_zero]
      · have hxi : x i = 0 := by
          rcases i with ⟨i, hilt⟩
          match i with
          | 0 | 1 | 2 | 3 | 9 => exact absurd (by simp) hi
          | 4 => exact hx4
          | 5 => exact hx5
          | 6 => exact hx6
          | 7 => exact hx7
          | 8 => exact hx8
        simp [hxi]
    · rw [hyz r hr, mul_zero, zero_mul]

/-! ### Part 3: Type G₂ in characteristic 3 (dim 14 = 7 + 7) -/

private lemma g2SC_diag : ∀ i k : Fin 14, g2SC i i k = 0 := by decide

private lemma g2SC_skew : ∀ i j k : Fin 14, g2SC i j k + g2SC j i k = 0 := by decide

private def g2NzOrient (i j : Fin 14) : List (Fin 14 × ZMod 3) :=
  match i.1, j.1 with
  | 0, 1 => [(2, 2)] | 0, 3 => [(12, 1)] | 0, 5 => [(4, 1)] | 0, 6 => [(1, 1)]
  | 0, 10 => [(5, 2)] | 0, 12 => [(0, 1)] | 0, 13 => [(0, 1)]
  | 1, 4 => [(12, 1)] | 1, 5 => [(3, 2)] | 1, 9 => [(0, 1)] | 1, 11 => [(5, 1)]
  | 1, 12 => [(1, 1)] | 1, 13 => [(1, 2)]
  | 2, 3 => [(1, 1)] | 2, 4 => [(0, 2)] | 2, 5 => [(12, 2)] | 2, 10 => [(3, 1)]
  | 2, 11 => [(4, 2)] | 2, 12 => [(2, 2)]
  | 3, 4 => [(5, 1)] | 3, 7 => [(2, 1)] | 3, 9 => [(4, 2)] | 3, 12 => [(3, 2)]
  | 3, 13 => [(3, 2)]
  | 4, 6 => [(3, 2)] | 4, 8 => [(2, 2)] | 4, 12 => [(4, 2)] | 4, 13 => [(4, 1)]
  | 5, 7 => [(0, 2)] | 5, 8 => [(1, 1)] | 5, 12 => [(5, 1)]
  | 6, 7 => [(8, 1)] | 6, 9 => [(13, 1)] | 6, 11 => [(10, 2)] | 6, 13 => [(6, 1)]
  | 7, 10 => [(12, 1), (13, 1)] | 7, 11 => [(9, 1)] | 7, 13 => [(7, 1)]
  | 8, 9 => [(7, 2)] | 8, 10 => [(6, 1)] | 8, 11 => [(12, 1), (13, 2)] | 8, 13 => [(8, 2)]
  | 9, 10 => [(11, 2)] | 9, 13 => [(9, 2)]
  | 10, 13 => [(10, 2)]
  | 11, 13 => [(11, 1)]
  | _, _ => []

private def g2NzFast (i j : Fin 14) : List (Fin 14 × ZMod 3) :=
  if i.1 < j.1 then g2NzOrient i j
  else if j.1 < i.1 then (g2NzOrient j i).map fun p => (p.1, -p.2)
  else []

private lemma g2SC_eq_nzFast : ∀ a b k : Fin 14,
    g2SC a b k = ((g2NzFast a b).map fun p => if p.1 = k then p.2 else 0).sum := by decide

private lemma g2SC_sum_fast (i j : Fin 14) (f : Fin 14 → ZMod 3) :
    (∑ r : Fin 14, f r * g2SC i j r) = ((g2NzFast i j).map fun p => f p.1 * p.2).sum := by
  have hpair : ∀ l : List (Fin 14 × ZMod 3),
      (∑ r : Fin 14, f r * (l.map fun p => if p.1 = r then p.2 else 0).sum) =
      (l.map fun p => f p.1 * p.2).sum := by
    intro l
    induction l with
    | nil => simp
    | cons q t ih =>
      simp only [List.map_cons, List.sum_cons, mul_add, Finset.sum_add_distrib]
      have hhead : (∑ r : Fin 14, f r * (if q.1 = r then q.2 else 0)) = f q.1 * q.2 := by
        rw [Finset.sum_eq_single q.1]
        · simp
        · intro r _ hr; simp [Ne.symm hr]
        · intro h; exact absurd (Finset.mem_univ q.1) h
      rw [ih, hhead]
  have h1 : (∑ r : Fin 14, f r * g2SC i j r) =
      ∑ r : Fin 14, f r * ((g2NzFast i j).map fun p => if p.1 = r then p.2 else 0).sum :=
    Finset.sum_congr rfl fun r _ => by rw [g2SC_eq_nzFast i j r]
  rw [h1]
  exact hpair (g2NzFast i j)

private def g2JacTriple (i j l : Fin 14) : Bool :=
  let t1 := (g2NzFast j l).flatMap fun p => (g2NzFast i p.1).map fun q => (q.1, q.2 * p.2)
  let t2 := (g2NzFast l i).flatMap fun p => (g2NzFast j p.1).map fun q => (q.1, q.2 * p.2)
  let t3 := (g2NzFast i j).flatMap fun p => (g2NzFast l p.1).map fun q => (q.1, q.2 * p.2)
  let all := t1 ++ t2 ++ t3
  all.all fun x =>
    ((all.filter fun y => y.1 == x.1).map Prod.snd).sum == (0 : ZMod 3)

private lemma g2JacTriple_true : ∀ i j l : Fin 14, i.1 < j.1 → j.1 < l.1 → g2JacTriple i j l = true := by
  decide

private lemma g2SC_jacobi_ordered (i j l m : Fin 14) (hij : i.1 < j.1) (hjl : j.1 < l.1) :
    (∑ r : Fin 14, g2SC i r m * g2SC j l r) +
    (∑ r : Fin 14, g2SC j r m * g2SC l i r) +
    (∑ r : Fin 14, g2SC l r m * g2SC i j r) = 0 := by

  rw [g2SC_sum_fast j l, g2SC_sum_fast l i, g2SC_sum_fast i j]
  have hflat : ∀ (a : Fin 14) (u : List (Fin 14 × ZMod 3)),
      (u.map fun p => g2SC a p.1 m * p.2).sum =
      (((u.flatMap fun p => (g2NzFast a p.1).map fun q => (q.1, q.2 * p.2)).filter
        fun y => y.1 == m).map Prod.snd).sum := by
    intro a u
    induction u with
    | nil => rfl
    | cons p t ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.filter_append,
        List.map_append, List.sum_append]
      rw [ih]
      congr 1
      rw [g2SC_eq_nzFast a p.1 m]
      generalize g2NzFast a p.1 = v
      induction v with
      | nil => simp
      | cons q w ihw =>
        simp only [List.map_cons, List.sum_cons, add_mul, List.filter_cons]
        rw [ihw]
        by_cases hqm : q.1 = m
        · simp [hqm]
        · simp [hqm]
  rw [hflat i, hflat j, hflat l]
  set t1 := (g2NzFast j l).flatMap fun p => (g2NzFast i p.1).map fun q => (q.1, q.2 * p.2)
  set t2 := (g2NzFast l i).flatMap fun p => (g2NzFast j p.1).map fun q => (q.1, q.2 * p.2)
  set t3 := (g2NzFast i j).flatMap fun p => (g2NzFast l p.1).map fun q => (q.1, q.2 * p.2)
  set all := t1 ++ t2 ++ t3
  have hcomb :
      ((t1.filter fun y => y.1 == m).map Prod.snd).sum +
      ((t2.filter fun y => y.1 == m).map Prod.snd).sum +
      ((t3.filter fun y => y.1 == m).map Prod.snd).sum =
      ((all.filter fun y => y.1 == m).map Prod.snd).sum := by
    simp [all, List.filter_append, List.map_append, List.sum_append, add_assoc]
  rw [hcomb]
  by_cases hmem : ∃ x ∈ all, x.1 = m
  · rcases hmem with ⟨x, hxall, hxm⟩
    have h3 := g2JacTriple_true i j l hij hjl
    dsimp only [g2JacTriple] at h3
    have h4 := List.all_eq_true.mp h3 x hxall
    rw [hxm] at h4
    exact of_decide_eq_true h4
  · have hnil : all.filter (fun y => y.1 == m) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      simp only [beq_iff_eq]
      exact fun heq => hmem ⟨x, hx, heq⟩
    rw [hnil]; rfl

private lemma g2SC_jacobi (i j l m : Fin 14) :
    (∑ r : Fin 14, g2SC i r m * g2SC j l r) +
    (∑ r : Fin 14, g2SC j r m * g2SC l i r) +
    (∑ r : Fin 14, g2SC l r m * g2SC i j r) = 0 := by
  have hneg : ∀ a b k : Fin 14, g2SC b a k = -g2SC a b k := fun a b k =>
    eq_neg_of_add_eq_zero_right (g2SC_skew a b k)
  have hcyc : ∀ a b c : Fin 14,
      (∑ r : Fin 14, g2SC a r m * g2SC b c r) +
      (∑ r : Fin 14, g2SC b r m * g2SC c a r) +
      (∑ r : Fin 14, g2SC c r m * g2SC a b r) = 0 →
      (∑ r : Fin 14, g2SC b r m * g2SC c a r) +
      (∑ r : Fin 14, g2SC c r m * g2SC a b r) +
      (∑ r : Fin 14, g2SC a r m * g2SC b c r) = 0 := fun a b c h => by
    rw [← h, add_assoc (∑ r, g2SC a r m * g2SC b c r), add_comm (∑ r, g2SC a r m * g2SC b c r)]
  have hswap : ∀ a b c : Fin 14,
      (∑ r : Fin 14, g2SC a r m * g2SC b c r) +
      (∑ r : Fin 14, g2SC b r m * g2SC c a r) +
      (∑ r : Fin 14, g2SC c r m * g2SC a b r) = 0 →
      (∑ r : Fin 14, g2SC b r m * g2SC a c r) +
      (∑ r : Fin 14, g2SC a r m * g2SC c b r) +
      (∑ r : Fin 14, g2SC c r m * g2SC b a r) = 0 := by
    intro a b c h
    have h1 : (∑ r : Fin 14, g2SC b r m * g2SC a c r) =
        -(∑ r : Fin 14, g2SC b r m * g2SC c a r) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [hneg c a r, mul_neg]
    have h2 : (∑ r : Fin 14, g2SC a r m * g2SC c b r) =
        -(∑ r : Fin 14, g2SC a r m * g2SC b c r) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [hneg b c r, mul_neg]
    have h3 : (∑ r : Fin 14, g2SC c r m * g2SC b a r) =
        -(∑ r : Fin 14, g2SC c r m * g2SC a b r) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ => by rw [hneg a b r, mul_neg]
    rw [h1, h2, h3, ← neg_add, ← neg_add, add_comm (∑ r, g2SC b r m * g2SC c a r), h, neg_zero]
  have hpair : ∀ a b : Fin 14,
      (∑ r : Fin 14, g2SC a r m * g2SC b b r) +
      (∑ r : Fin 14, g2SC b r m * g2SC b a r) +
      (∑ r : Fin 14, g2SC b r m * g2SC a b r) = 0 := by
    intro a b
    have h1 : (∑ r : Fin 14, g2SC a r m * g2SC b b r) = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [g2SC_diag, mul_zero]
    rw [h1, zero_add, ← Finset.sum_add_distrib]
    exact Finset.sum_eq_zero fun r _ => by rw [← mul_add, g2SC_skew b a r, mul_zero]
  by_cases hjl : j = l
  · subst hjl; exact hpair i j
  by_cases hij : i = j
  · subst hij; exact hcyc l i i (hpair l i)
  by_cases hli : l = i
  · subst hli; exact hcyc l l j (hcyc j l l (hpair j l))
  have hij_ne : i.1 ≠ j.1 := fun h => hij (Fin.ext h)
  have hjl_ne : j.1 ≠ l.1 := fun h => hjl (Fin.ext h)
  have hli_ne : l.1 ≠ i.1 := fun h => hli (Fin.ext h)
  by_cases h1 : i.1 < j.1
  · by_cases h2 : j.1 < l.1
    · exact g2SC_jacobi_ordered i j l m h1 h2
    · by_cases h3 : i.1 < l.1
      · exact hcyc l i j (hswap i l j (g2SC_jacobi_ordered i l j m h3 (by omega)))
      · exact hcyc l i j (g2SC_jacobi_ordered l i j m (by omega) h1)
  · by_cases h2 : i.1 < l.1
    · exact hswap j i l (g2SC_jacobi_ordered j i l m (by omega) h2)
    · by_cases h3 : j.1 < l.1
      · exact hcyc l i j (hcyc j l i (g2SC_jacobi_ordered j l i m h3 (by omega)))
      · exact hcyc l i j (hcyc j l i (hswap l j i (g2SC_jacobi_ordered l j i m (by omega) (by omega))))

private def dSigmaG2Src (k : Fin 14) : Option (Fin 14 × ZMod 3) :=
  match k.1 with
  | 0 => some (6, 1)
  | 1 => some (7, 1)
  | 2 => some (8, 2)
  | 3 => some (9, 1)
  | 4 => some (10, 1)
  | 5 => some (11, 2)
  | 12 => some (13, 1)
  | _ => none

private def dSigmaG2Dst (a : Fin 14) : Option (Fin 14 × ZMod 3) :=
  match a.1 with
  | 6 => some (0, 1)
  | 7 => some (1, 1)
  | 8 => some (2, 2)
  | 9 => some (3, 1)
  | 10 => some (4, 1)
  | 11 => some (5, 2)
  | 13 => some (12, 1)
  | _ => none

private lemma algebraMap_zmod3_two (L : Type*) [CommRing L] [Algebra (ZMod 3) L] :
    algebraMap (ZMod 3) L (2 : ZMod 3) = -1 := by
  have h : (2 : ZMod 3) = -1 := by decide
  rw [h, map_neg, map_one]

private lemma algebraMap_zmod3_ne_zero (L : Type*) [Field L] [Algebra (ZMod 3) L]
    (c : ZMod 3) (hc : c ≠ 0) : algebraMap (ZMod 3) L c ≠ 0 := by
  have h : c = 1 ∨ c = 2 := by
    have : ∀ a : ZMod 3, a ≠ 0 → a = 1 ∨ a = 2 := by decide
    exact this c hc
  rcases h with rfl | rfl
  · rw [map_one]; exact one_ne_zero
  · rw [algebraMap_zmod3_two L]; exact neg_ne_zero.mpr one_ne_zero

private lemma dSigmaG2_eq_src (L : Type*) [CommRing L] [Algebra (ZMod 3) L]
    (x : Fin 14 → L) (k : Fin 14) :
    dSigmaG2 L x k = match dSigmaG2Src k with
      | some (a, s) => x a * algebraMap (ZMod 3) L s
      | none => 0 := by
  rcases k with ⟨k, hk⟩
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 =>
    dsimp [dSigmaG2, dSigmaG2Src]; simp [algebraMap_zmod3_two]; try rfl

private lemma dSigmaG2_inv1 : ∀ k a s, dSigmaG2Src k = some (a, s) → dSigmaG2Dst a = some (k, s) := by
  decide

private lemma dSigmaG2_inv2 : ∀ a k s, dSigmaG2Dst a = some (k, s) → dSigmaG2Src k = some (a, s) := by
  decide

private lemma dSigmaG2_endo_sc : ∀ i j m : Fin 14,
    (match dSigmaG2Src m with | some (r, s) => g2SC i j r * s | none => 0) =
    match dSigmaG2Dst i, dSigmaG2Dst j with
    | some (a, sa), some (b, sb) => sa * sb * g2SC a b m
    | _, _ => 0 := by decide

private lemma dSigmaG2_isLieEndo (L : Type*) [CommRing L] [Algebra (ZMod 3) L] :
    IsLieEndo L (bracketG2 L) (dSigmaG2 L) :=
  isLieEndo_of_partialBijection 3 14 g2SC L (dSigmaG2 L) dSigmaG2Src dSigmaG2Dst
    (by intro x k; rw [dSigmaG2_eq_src L x k]; cases dSigmaG2Src k <;> rfl) dSigmaG2_inv1 dSigmaG2_inv2
    (by intro i j m; have h := dSigmaG2_endo_sc i j m; cases hm : dSigmaG2Src m <;> cases hi : dSigmaG2Dst i <;> cases hj : dSigmaG2Dst j <;> simp only [hm, hi, hj] at h <;> first | rfl | exact h)

private lemma dSigmaG2_sq (L : Type*) [CommRing L] (x : Fin 14 → L) :
    dSigmaG2 L (dSigmaG2 L x) = 0 := by
  funext k; rcases k with ⟨k, hk⟩
  match k with
  | 0 | 1 | 3 | 4 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 => rfl
  | 2 | 5 => exact neg_zero

private lemma dSigmaG2_ker (L : Type*) [CommRing L] :
    {x | dSigmaG2 L x = 0} = shortIdealG2 L := by
  ext x
  change dSigmaG2 L x = 0 ↔ ∀ i : Fin 14, 6 ≤ i.1 → i.1 ≠ 12 → x i = 0
  constructor
  · intro hx i hi1 hi2
    rcases i with ⟨i, hilt⟩
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 12 => simp at hi1 hi2
    | 6 => exact congrFun hx 0
    | 7 => exact congrFun hx 1
    | 8 => exact neg_eq_zero.mp (congrFun hx 2)
    | 9 => exact congrFun hx 3
    | 10 => exact congrFun hx 4
    | 11 => exact neg_eq_zero.mp (congrFun hx 5)
    | 13 => exact congrFun hx 12
  · intro hx
    funext k; rcases k with ⟨k, hk⟩
    match k with
    | 0 => exact hx 6 (by omega) (by omega)
    | 1 => exact hx 7 (by omega) (by omega)
    | 2 => change -x 8 = 0; rw [hx 8 (by omega) (by omega), neg_zero]
    | 3 => exact hx 9 (by omega) (by omega)
    | 4 => exact hx 10 (by omega) (by omega)
    | 5 => change -x 11 = 0; rw [hx 11 (by omega) (by omega), neg_zero]
    | 6 | 7 | 8 | 9 | 10 | 11 | 13 => rfl
    | 12 => exact hx 13 (by omega) (by omega)

private lemma dSigmaG2_range (L : Type*) [CommRing L] :
    Set.range (dSigmaG2 L) = shortIdealG2 L := by
  ext y
  change (∃ x, dSigmaG2 L x = y) ↔ ∀ i : Fin 14, 6 ≤ i.1 → i.1 ≠ 12 → y i = 0
  constructor
  · rintro ⟨x, rfl⟩ i hi1 hi2
    rcases i with ⟨i, hilt⟩
    match i with
    | 0 | 1 | 2 | 3 | 4 | 5 | 12 => simp at hi1 hi2
    | 6 | 7 | 8 | 9 | 10 | 11 | 13 => rfl
  · intro hy
    refine ⟨fun i => match i.1 with
      | 6 => y 0 | 7 => y 1 | 8 => -y 2 | 9 => y 3 | 10 => y 4 | 11 => -y 5 | 13 => y 12 | _ => 0,
      ?_⟩
    funext k; rcases k with ⟨k, hk⟩
    match k with
    | 0 | 1 | 3 | 4 | 12 => rfl
    | 2 => exact neg_neg (y 2)
    | 5 => exact neg_neg (y 5)
    | 6 => exact (hy 6 (by omega) (by omega)).symm
    | 7 => exact (hy 7 (by omega) (by omega)).symm
    | 8 => exact (hy 8 (by omega) (by omega)).symm
    | 9 => exact (hy 9 (by omega) (by omega)).symm
    | 10 => exact (hy 10 (by omega) (by omega)).symm
    | 11 => exact (hy 11 (by omega) (by omega)).symm
    | 13 => exact (hy 13 (by omega) (by omega)).symm

private lemma dSigmaG2_comm_aut (L : Type*) [CommRing L] (θ : L ≃+* L) (x : Fin 14 → L) :
    dSigmaG2 L (fun i => θ (x i)) = fun i => θ (dSigmaG2 L x i) := by
  funext k; rcases k with ⟨k, hk⟩
  match k with
  | 0 | 1 | 3 | 4 | 12 => rfl
  | 2 => exact (map_neg θ (x 8)).symm
  | 5 => exact (map_neg θ (x 11)).symm
  | 6 | 7 | 8 | 9 | 10 | 11 | 13 => exact (map_zero θ).symm

private lemma g2SC_short_ideal : ∀ i j k : Fin 14,
    (j.1 < 6 ∨ j.1 = 12) → (6 ≤ k.1 ∧ k.1 ≠ 12) → g2SC i j k = 0 := by decide

private lemma shortIdealG2_isLieIdeal (L : Type*) [CommRing L] [Algebra (ZMod 3) L] :
    IsLieIdeal L (bracketG2 L) (shortIdealG2 L) := by
  refine ⟨Set.subset_univ _, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro x hx y hy i hi1 hi2
    simp [hx i hi1 hi2, hy i hi1 hi2]
  · intro c x hx i hi1 hi2
    simp [hx i hi1 hi2]
  · intro x _ y hy k hk1 hk2
    simp only [bracketG2, chevalleyBracket]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j.1 < 6 ∨ j.1 = 12
    · rw [g2SC_short_ideal i j k hj ⟨hk1, hk2⟩, map_zero, mul_zero]
    · have hyj : y j = 0 := hy j (by omega) (by omega)
      simp [hyj]

private lemma basis_mem_shortIdealG2 (L : Type*) [CommRing L] (i : Fin 14)
    (hi : i.1 < 6 ∨ i.1 = 12) : basis L i ∈ shortIdealG2 L := by
  intro k hk1 hk2
  have hne : k ≠ i := fun h => by subst h; omega
  exact basis_apply_ne L hne

private lemma g2_br_e12_eq (L : Type*) [CommRing L] [Algebra (ZMod 3) L]
    (x : Fin 14 → L) (k : Fin 14) :
    bracketG2 L (basis L 12) x k = x k * algebraMap (ZMod 3) L (g2SC 12 k k) := by
  rw [bracketG2, chevalleyBracket_basis_left]
  rw [Finset.sum_eq_single k]
  · intro j _ hjk
    have h0 : ∀ a b : Fin 14, a ≠ b → g2SC 12 a b = 0 := by decide
    rw [h0 j k hjk, map_zero, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma g2_simple (L : Type) [Field L] [Algebra (ZMod 3) L] :
    ∀ J, IsSubIdeal L (bracketG2 L) (shortIdealG2 L) J → J = {0} ∨ J = shortIdealG2 L := by
  intro J hJ
  by_cases hJ0 : ∀ x ∈ J, x = 0
  · left
    ext x
    exact ⟨fun hx => hJ0 x hx, fun hx => by rw [hx]; exact hJ.2.1⟩
  · right
    have hex : ∃ x ∈ J, x ≠ 0 := by
      by_contra hall
      apply hJ0
      intro x hx
      by_contra hne
      exact hall ⟨x, hx, hne⟩
    rcases hex with ⟨x, hxJ, hxne⟩
    have hxS : x ∈ shortIdealG2 L := hJ.1 hxJ
    have h2L : algebraMap (ZMod 3) L (2 : ZMod 3) = -1 := algebraMap_zmod3_two L
    have h12 : basis L 12 ∈ J := by
      by_cases hroots : x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 ∧ x 3 = 0 ∧ x 4 = 0 ∧ x 5 = 0
      · have hx12 : x 12 ≠ 0 := by
          intro h0
          apply hxne
          funext k
          rcases k with ⟨k, hk⟩
          match k with
          | 0 => exact hroots.1
          | 1 => exact hroots.2.1
          | 2 => exact hroots.2.2.1
          | 3 => exact hroots.2.2.2.1
          | 4 => exact hroots.2.2.2.2.1
          | 5 => exact hroots.2.2.2.2.2
          | 6 => exact hxS 6 (by omega) (by omega)
          | 7 => exact hxS 7 (by omega) (by omega)
          | 8 => exact hxS 8 (by omega) (by omega)
          | 9 => exact hxS 9 (by omega) (by omega)
          | 10 => exact hxS 10 (by omega) (by omega)
          | 11 => exact hxS 11 (by omega) (by omega)
          | 13 => exact hxS 13 (by omega) (by omega)
          | 12 => exact h0
        have heq : (x 12)⁻¹ • x = basis L 12 := by
          funext k
          rcases k with ⟨k, hk⟩
          match k with
          | 0 => simp [basis, hroots.1]
          | 1 => simp [basis, hroots.2.1]
          | 2 => simp [basis, hroots.2.2.1]
          | 3 => simp [basis, hroots.2.2.2.1]
          | 4 => simp [basis, hroots.2.2.2.2.1]
          | 5 => simp [basis, hroots.2.2.2.2.2]
          | 6 => simp [basis, hxS 6 (by omega) (by omega)]
          | 7 => simp [basis, hxS 7 (by omega) (by omega)]
          | 8 => simp [basis, hxS 8 (by omega) (by omega)]
          | 9 => simp [basis, hxS 9 (by omega) (by omega)]
          | 10 => simp [basis, hxS 10 (by omega) (by omega)]
          | 11 => simp [basis, hxS 11 (by omega) (by omega)]
          | 13 => simp [basis, hxS 13 (by omega) (by omega)]
          | 12 => simp [basis, inv_mul_cancel₀ hx12]
        rw [← heq]
        exact hJ.2.2.2.1 _ x hxJ
      · have hb12 : basis L 12 ∈ shortIdealG2 L := basis_mem_shortIdealG2 L 12 (Or.inr rfl)
        set dx := bracketG2 L (basis L 12) x
        set ddx := bracketG2 L (basis L 12) dx
        have hdxJ : dx ∈ J := hJ.2.2.2.2 _ hb12 x hxJ
        have hddxJ : ddx ∈ J := hJ.2.2.2.2 _ hb12 dx hdxJ
        set y1 := dx + ddx
        set y2 := ddx + (-1 : L) • dx
        have hy1J : y1 ∈ J := hJ.2.2.1 _ hdxJ _ hddxJ
        have hy2J : y2 ∈ J := hJ.2.2.1 _ hddxJ _ (hJ.2.2.2.1 (-1) _ hdxJ)
        have h2a : ∀ a : L, a + a = -a := by
          intro a
          have h3 : (1 : ZMod 3) + 1 + 1 = 0 := by decide
          have h3L : (1 : L) + 1 + 1 = 0 := by
            simpa using congrArg (algebraMap (ZMod 3) L) h3
          have hmul : ((1 : L) + 1 + 1) * a = 0 := by rw [h3L, zero_mul]
          rw [add_mul, add_mul, one_mul] at hmul
          exact eq_neg_of_add_eq_zero_left hmul
        have hy1_coord : ∀ k : Fin 14, y1 k =
            if k.1 = 2 ∨ k.1 = 3 ∨ k.1 = 4 then -x k else 0 := by
          intro k
          simp only [y1, ddx, dx, Pi.add_apply]
          rw [g2_br_e12_eq L (bracketG2 L (basis L 12) x) k, g2_br_e12_eq L x k]
          have hval : ∀ c : Fin 14,
              g2SC 12 c c = if c.1 = 2 ∨ c.1 = 3 ∨ c.1 = 4 then 1
                else if c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 5 then 2 else 0 := by decide
          rw [hval k]
          split_ifs
          · simp [h2a]
          · simp [h2L]
          · simp
        have hy2_coord : ∀ k : Fin 14, y2 k =
            if k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 5 then -x k else 0 := by
          intro k
          simp only [y2, ddx, dx, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          rw [g2_br_e12_eq L (bracketG2 L (basis L 12) x) k, g2_br_e12_eq L x k]
          have hval : ∀ c : Fin 14,
              g2SC 12 c c = if c.1 = 2 ∨ c.1 = 3 ∨ c.1 = 4 then 1
                else if c.1 = 0 ∨ c.1 = 1 ∨ c.1 = 5 then 2 else 0 := by decide
          rw [hval k]
          by_cases h1 : k.1 = 2 ∨ k.1 = 3 ∨ k.1 = 4
          · have h2 : ¬ (k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 5) := by omega
            simp only [h1, h2, ↓reduceIte, map_one, mul_one, neg_one_mul, add_neg_cancel]
          · by_cases h2 : k.1 = 0 ∨ k.1 = 1 ∨ k.1 = 5
            · simp only [h1, h2, ↓reduceIte, h2L, mul_neg, mul_one, neg_neg, neg_one_mul]
              exact h2a (x k)
            · simp only [h1, h2, ↓reduceIte, map_zero, mul_zero, add_zero]
        have hiso : ∀ (s r : Fin 14) (y : Fin 14 → L) (c : ZMod 3),
            (s.1 < 6 ∨ s.1 = 12) → y ∈ J → y r ≠ 0 → c ≠ 0 →
            (∀ j k : Fin 14, y j * algebraMap (ZMod 3) L (g2SC s j k) =
              if j = r ∧ k = 12 then y r * algebraMap (ZMod 3) L c else 0) →
            basis L 12 ∈ J := by
          intro s r y c hs hyJ hyr hc hterm
          have hbrJ : bracketG2 L (basis L s) y ∈ J :=
            hJ.2.2.2.2 _ (basis_mem_shortIdealG2 L s hs) y hyJ
          have hbr_eq : bracketG2 L (basis L s) y =
              (y r * algebraMap (ZMod 3) L c) • basis L 12 := by
            funext k
            rw [bracketG2, chevalleyBracket_basis_left]
            simp only [Pi.smul_apply, smul_eq_mul, basis]
            rw [Finset.sum_eq_single r]
            · rw [hterm r k]; by_cases hk12 : k = 12 <;> simp [hk12]
            · intro j _ hjr; rw [hterm j k]; simp [hjr]
            · intro hr; exact absurd (Finset.mem_univ r) hr
          have hcL : algebraMap (ZMod 3) L c ≠ 0 := algebraMap_zmod3_ne_zero L c hc
          have hcoeff : y r * algebraMap (ZMod 3) L c ≠ 0 := mul_ne_zero hyr hcL
          have hsmul := hJ.2.2.2.1 (y r * algebraMap (ZMod 3) L c)⁻¹ _ hbrJ
          rw [hbr_eq, smul_smul, inv_mul_cancel₀ hcoeff, one_smul] at hsmul
          exact hsmul
        have hsupp1 : ∀ (s r : Fin 14) (c : ZMod 3),
            (∀ j k : Fin 14, (j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4) →
              g2SC s j k = if j = r ∧ k = 12 then c else 0) →
            ∀ j k : Fin 14, y1 j * algebraMap (ZMod 3) L (g2SC s j k) =
              if j = r ∧ k = 12 then y1 r * algebraMap (ZMod 3) L c else 0 := by
          intro s r c hsc j k
          by_cases hj : j.1 = 2 ∨ j.1 = 3 ∨ j.1 = 4
          · rw [hsc j k hj]
            split_ifs with h
            · rw [h.1]
            · simp
          · have hy1j : y1 j = 0 := by rw [hy1_coord j, if_neg hj]
            rw [hy1j, zero_mul]
            split_ifs with h
            · rw [h.1] at hy1j; rw [hy1j, zero_mul]
            · rfl
        have hsupp2 : ∀ (s r : Fin 14) (c : ZMod 3),
            (∀ j k : Fin 14, (j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 5) →
              g2SC s j k = if j = r ∧ k = 12 then c else 0) →
            ∀ j k : Fin 14, y2 j * algebraMap (ZMod 3) L (g2SC s j k) =
              if j = r ∧ k = 12 then y2 r * algebraMap (ZMod 3) L c else 0 := by
          intro s r c hsc j k
          by_cases hj : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 5
          · rw [hsc j k hj]
            split_ifs with h
            · rw [h.1]
            · simp
          · have hy2j : y2 j = 0 := by rw [hy2_coord j, if_neg hj]
            rw [hy2j, zero_mul]
            split_ifs with h
            · rw [h.1] at hy2j; rw [hy2j, zero_mul]
            · rfl
        by_cases h0 : x 0 ≠ 0
        · exact hiso 3 0 y2 2 (Or.inl (by omega)) hy2J (by rw [hy2_coord 0]; simp [h0])
            (by decide) (hsupp2 3 0 2 (by decide))
        · by_cases h1 : x 1 ≠ 0
          · exact hiso 4 1 y2 2 (Or.inl (by omega)) hy2J (by rw [hy2_coord 1]; simp [h1])
              (by decide) (hsupp2 4 1 2 (by decide))
          · by_cases h2 : x 2 ≠ 0
            · exact hiso 5 2 y1 1 (Or.inl (by omega)) hy1J (by rw [hy1_coord 2]; simp [h2])
                (by decide) (hsupp1 5 2 1 (by decide))
            · by_cases h3 : x 3 ≠ 0
              · exact hiso 0 3 y1 1 (Or.inl (by omega)) hy1J (by rw [hy1_coord 3]; simp [h3])
                  (by decide) (hsupp1 0 3 1 (by decide))
              · by_cases h4 : x 4 ≠ 0
                · exact hiso 1 4 y1 1 (Or.inl (by omega)) hy1J (by rw [hy1_coord 4]; simp [h4])
                    (by decide) (hsupp1 1 4 1 (by decide))
                · have h5 : x 5 ≠ 0 := by
                    intro h50; exact hroots ⟨not_not.mp h0, not_not.mp h1, not_not.mp h2,
                      not_not.mp h3, not_not.mp h4, h50⟩
                  exact hiso 2 5 y2 2 (Or.inl (by omega)) hy2J (by rw [hy2_coord 5]; simp [h5])
                    (by decide) (hsupp2 2 5 2 (by decide))
    have hshort_basis : ∀ r : Fin 14, (r.1 < 6 ∨ r.1 = 12) → basis L r ∈ J := by
      intro r hr
      rcases hr with hr6 | hr12
      · have hbrJ : bracketG2 L (basis L r) (basis L 12) ∈ J :=
          hJ.2.2.2.2 _ (basis_mem_shortIdealG2 L r (Or.inl hr6)) _ h12
        have hbr_eq : bracketG2 L (basis L r) (basis L 12) =
            algebraMap (ZMod 3) L (g2SC r 12 r) • basis L r := by
          funext k
          rw [bracketG2, chevalleyBracket_basis]
          simp only [Pi.smul_apply, smul_eq_mul, basis]
          by_cases hkr : k = r
          · subst hkr; simp
          · simp only [hkr, ↓reduceIte, mul_zero]
            have h0 : ∀ a b : Fin 14, a ≠ b → g2SC a 12 b = 0 := by decide
            rw [h0 r k (Ne.symm hkr), map_zero]
        have hnz : g2SC r 12 r ≠ 0 := by
          have : ∀ a : Fin 14, a.1 < 6 → g2SC a 12 a ≠ 0 := by decide
          exact this r hr6
        have hcL : algebraMap (ZMod 3) L (g2SC r 12 r) ≠ 0 := algebraMap_zmod3_ne_zero L _ hnz
        have hsmul := hJ.2.2.2.1 (algebraMap (ZMod 3) L (g2SC r 12 r))⁻¹ _ hbrJ
        rw [hbr_eq, smul_smul, inv_mul_cancel₀ hcL, one_smul] at hsmul
        exact hsmul
      · have : r = 12 := Fin.ext hr12
        rwa [this]
    ext y
    constructor
    · exact fun hy => hJ.1 hy
    · intro hy
      rw [eq_sum_smul_basis y]
      refine subIdeal_sum_mem hJ Finset.univ _ fun i _ => ?_
      by_cases hi : i.1 < 6 ∨ i.1 = 12
      · exact hJ.2.2.2.1 (y i) _ (hshort_basis i hi)
      · have hyi : y i = 0 := hy i (by omega) (by omega)
        rw [hyi, zero_smul]
        exact hJ.2.1

private lemma g2_cent_zero (L : Type) [Field L] [Algebra (ZMod 3) L]
    (x : Fin 14 → L) (hx : ∀ y ∈ shortIdealG2 L, bracketG2 L x y = 0) : x = 0 := by
  have h2L : algebraMap (ZMod 3) L (2 : ZMod 3) = -1 := algebraMap_zmod3_two L
  have hstep : ∀ (j k : Fin 14), (j.1 < 6 ∨ j.1 = 12) →
      ∑ i : Fin 14, x i * algebraMap (ZMod 3) L (g2SC i j k) = 0 := by
    intro j k hj
    have h := congrFun (hx (basis L j) (basis_mem_shortIdealG2 L j hj)) k
    rwa [bracketG2, chevalleyBracket_basis_right] at h
  have helim : ∀ (target j k : Fin 14), (j.1 < 6 ∨ j.1 = 12) →
      g2SC target j k ≠ 0 →
      (∀ a : Fin 14, a ≠ target → g2SC a j k = 0) → x target = 0 := by
    intro target j k hj hnz hother
    have h := hstep j k hj
    rw [Finset.sum_eq_single target] at h
    · have hcL : algebraMap (ZMod 3) L (g2SC target j k) ≠ 0 := by
        have h12 : ∀ c : ZMod 3, c ≠ 0 → c = 1 ∨ c = 2 := by decide
        rcases h12 (g2SC target j k) hnz with h1 | h2
        · rw [h1, map_one]; exact one_ne_zero
        · rw [h2, h2L]; exact neg_ne_zero.mpr one_ne_zero
      exact (mul_eq_zero.mp h).resolve_right hcL
    · intro a _ ha; rw [hother a ha, map_zero, mul_zero]
    · intro h0; exact absurd (Finset.mem_univ target) h0
  have h6 : x 6 = 0 := helim 6 0 1 (Or.inl (by omega)) (by decide) (by decide)
  have h1 : x 1 = 0 := helim 1 0 2 (Or.inl (by omega)) (by decide) (by decide)
  have h5 : x 5 = 0 := helim 5 0 4 (Or.inl (by omega)) (by decide) (by decide)
  have h10 : x 10 = 0 := helim 10 0 5 (Or.inl (by omega)) (by decide) (by decide)
  have h3 : x 3 = 0 := helim 3 0 12 (Or.inl (by omega)) (by decide) (by decide)
  have h9 : x 9 = 0 := helim 9 1 0 (Or.inl (by omega)) (by decide) (by decide)
  have h0 : x 0 = 0 := helim 0 1 2 (Or.inl (by omega)) (by decide) (by decide)
  have h11 : x 11 = 0 := helim 11 1 5 (Or.inl (by omega)) (by decide) (by decide)
  have h4 : x 4 = 0 := helim 4 1 12 (Or.inl (by omega)) (by decide) (by decide)
  have h12 : x 12 = 0 := helim 12 2 2 (Or.inl (by omega)) (by decide) (by decide)
  have h2 : x 2 = 0 := helim 2 3 1 (Or.inl (by omega)) (by decide) (by decide)
  have h7 : x 7 = 0 := helim 7 3 2 (Or.inl (by omega)) (by decide) (by decide)
  have h8 : x 8 = 0 := helim 8 4 2 (Or.inl (by omega)) (by decide) (by decide)
  have h13 : x 13 = 0 := by
    have h := hstep 0 0 (Or.inl (by omega))
    rw [Finset.sum_eq_single 13] at h
    · have hsc : g2SC 13 0 0 = 2 := by decide
      rw [hsc, h2L] at h; simpa using h
    · intro i _ hi
      by_cases hi12 : i = 12
      · subst hi12; simp [h12]
      · have : ∀ a : Fin 14, a ≠ 12 → a ≠ 13 → g2SC a 0 0 = 0 := by decide
        rw [this i hi12 hi, map_zero, mul_zero]
    · intro h0'; exact absurd (Finset.mem_univ 13) h0'
  funext k; rcases k with ⟨k, hk⟩
  match k with
  | 0 => exact h0 | 1 => exact h1 | 2 => exact h2 | 3 => exact h3
  | 4 => exact h4 | 5 => exact h5 | 6 => exact h6 | 7 => exact h7
  | 8 => exact h8 | 9 => exact h9 | 10 => exact h10 | 11 => exact h11
  | 12 => exact h12 | 13 => exact h13

private lemma g2_all (L : Type) [Field L] [Algebra (ZMod 3) L] :
    IsLieBracket L (bracketG2 L) ∧
    IsLieEndo L (bracketG2 L) (dSigmaG2 L) ∧
    (∀ x, dSigmaG2 L (dSigmaG2 L x) = 0) ∧
    {x | dSigmaG2 L x = 0} = shortIdealG2 L ∧
    Set.range (dSigmaG2 L) = shortIdealG2 L ∧
    (∀ (θ : L ≃+* L) (x : Fin 14 → L), dSigmaG2 L (fun i => θ (x i)) = x → x = 0) ∧
    IsLieIdeal L (bracketG2 L) (shortIdealG2 L) ∧
    (∃ x ∈ shortIdealG2 L, ∃ y ∈ shortIdealG2 L, bracketG2 L x y ≠ 0) ∧
    (∀ J, IsSubIdeal L (bracketG2 L) (shortIdealG2 L) J → J = {0} ∨ J = shortIdealG2 L) ∧
    (∀ J, IsLieIdeal L (bracketG2 L) J → J = {0} ∨ J = shortIdealG2 L ∨ J = Set.univ) ∧
    (∀ φ, IsLieAut L (bracketG2 L) φ → ∀ x, x ∈ shortIdealG2 L ↔ φ x ∈ shortIdealG2 L) := by
  have hbr := chevalleyBracket_isLieBracket 3 14 g2SC L g2SC_diag g2SC_skew g2SC_jacobi
  have hendo := dSigmaG2_isLieEndo L
  have hker := dSigmaG2_ker L
  have him := dSigmaG2_range L
  have hideal := shortIdealG2_isLieIdeal L
  have hsimp := g2_simple L
  have hUA := ideal_unique_and_aut_invariant hbr hendo hker him hideal hsimp (g2_cent_zero L)
    ⟨basis L 0, basis_mem_shortIdealG2 L 0 (Or.inl (by omega)), fun h =>
      one_ne_zero (congrFun h 0)⟩
    ⟨basis L 6, fun h => one_ne_zero (h 6 (by omega) (by omega))⟩
  refine ⟨hbr, hendo, dSigmaG2_sq L, hker, him,
          fun θ x h => semilinear_fixed_eq_zero (dSigmaG2 L) (dSigmaG2_sq L)
            (dSigmaG2_comm_aut L) θ x h,
          hideal, ?_, hsimp, hUA.1, hUA.2⟩
  refine ⟨basis L 0, basis_mem_shortIdealG2 L 0 (Or.inl (by omega)),
          basis L 3, basis_mem_shortIdealG2 L 3 (Or.inl (by omega)), ?_⟩
  intro h
  have h12 := congrFun h 12
  rw [bracketG2, chevalleyBracket_basis] at h12
  have hsc : g2SC 0 3 12 = 1 := by decide
  rw [hsc, map_one] at h12
  exact one_ne_zero h12

/-! ### Part 4: Type F₄ in characteristic 2 (dim 52 = 26 + 26) -/

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma dot4_add_left (u v w : Fin 4 → ℤ) :
    dot4 (u + v) w = dot4 u w + dot4 v w := by
  simp only [dot4, Pi.add_apply, add_mul]; omega

private lemma dot4_neg_left (u v : Fin 4 → ℤ) : dot4 (-u) v = -dot4 u v := by
  simp only [dot4, Pi.neg_apply, neg_mul]; omega

private lemma dot4_sum_sq (u v : Fin 4 → ℤ) :
    dot4 (u + v) (u + v) = dot4 u u + dot4 v v + 2 * dot4 u v := by
  simp only [dot4, Pi.add_apply]
  have h : ∀ a b : ℤ, (a + b) * (a + b) = a * a + b * b + 2 * (a * b) := fun a b => by
    rw [add_mul, mul_add, mul_add, mul_comm b a]; omega
  rw [h, h, h, h]; omega

private lemma dot4_sum3_sq (u v w : Fin 4 → ℤ) :
    dot4 (u + v + w) (u + v + w) =
      dot4 u u + dot4 v v + dot4 w w + 2 * (dot4 u v + dot4 v w + dot4 w u) := by
  simp only [dot4, Pi.add_apply]
  have h : ∀ a b c : ℤ, (a + b + c) * (a + b + c) =
      a * a + b * b + c * c + 2 * (a * b + b * c + c * a) := fun a b c => by
    rw [add_mul, add_mul, mul_add, mul_add, mul_add, mul_add, mul_add, mul_add,
        mul_comm b a, mul_comm c b, mul_comm a c]; omega
  rw [h, h, h, h]; omega

/-- Fast O(1) 4-tuple representation and lookup for `F₄` roots. -/
private def f4Vec (i : Fin 48) : ℤ × ℤ × ℤ × ℤ :=
  (f4Roots i 0, f4Roots i 1, f4Roots i 2, f4Roots i 3)

private def f4Lookup (v : ℤ × ℤ × ℤ × ℤ) : Option (Fin 48) :=
  let (a, b, c, d) := v
  let n2 := a * a + b * b + c * c + d * d
  if n2 = 4 then
    if b = 0 ∧ c = 0 ∧ d = 0 then if a = 2 then some 0 else if a = -2 then some 1 else none
    else if a = 0 ∧ c = 0 ∧ d = 0 then if b = 2 then some 2 else if b = -2 then some 3 else none
    else if a = 0 ∧ b = 0 ∧ d = 0 then if c = 2 then some 4 else if c = -2 then some 5 else none
    else if a = 0 ∧ b = 0 ∧ c = 0 then if d = 2 then some 6 else if d = -2 then some 7 else none
    else if (a = 1 ∨ a = -1) ∧ (b = 1 ∨ b = -1) ∧ (c = 1 ∨ c = -1) ∧ (d = 1 ∨ d = -1) then
      let m := (if a = 1 then 0 else 1) + (if b = 1 then 0 else 2) +
               (if c = 1 then 0 else 4) + (if d = 1 then 0 else 8)
      if hm : 8 + m < 48 then some ⟨8 + m, hm⟩ else none
    else none
  else if n2 = 8 ∧ a % 2 = 0 ∧ b % 2 = 0 ∧ c % 2 = 0 ∧ d % 2 = 0 then
    if c = 0 ∧ d = 0 then
      let m := (if a = 2 then 0 else 1) + (if b = 2 then 0 else 2)
      if hm : 24 + m < 48 then some ⟨24 + m, hm⟩ else none
    else if b = 0 ∧ d = 0 then
      let m := (if a = 2 then 0 else 1) + (if c = 2 then 0 else 2)
      if hm : 28 + m < 48 then some ⟨28 + m, hm⟩ else none
    else if b = 0 ∧ c = 0 then
      let m := (if a = 2 then 0 else 1) + (if d = 2 then 0 else 2)
      if hm : 32 + m < 48 then some ⟨32 + m, hm⟩ else none
    else if a = 0 ∧ d = 0 then
      let m := (if b = 2 then 0 else 1) + (if c = 2 then 0 else 2)
      if hm : 36 + m < 48 then some ⟨36 + m, hm⟩ else none
    else if a = 0 ∧ c = 0 then
      let m := (if b = 2 then 0 else 1) + (if d = 2 then 0 else 2)
      if hm : 40 + m < 48 then some ⟨40 + m, hm⟩ else none
    else if a = 0 ∧ b = 0 then
      let m := (if c = 2 then 0 else 1) + (if d = 2 then 0 else 2)
      if hm : 44 + m < 48 then some ⟨44 + m, hm⟩ else none
    else none
  else none

private lemma f4Lookup_vec : ∀ i : Fin 48, f4Lookup (f4Vec i) = some i := by decide

private lemma f4Roots_eq_iff_vec (u v : Fin 4 → ℤ) :
    u = v ↔ (u 0, u 1, u 2, u 3) = (v 0, v 1, v 2, v 3) := by
  constructor
  · intro h; rw [h]
  · intro h
    funext c; rcases c with ⟨c, hc⟩
    match c with
    | 0 => exact congrArg Prod.fst h
    | 1 => exact congrArg (fun p => p.2.1) h
    | 2 => exact congrArg (fun p => p.2.2.1) h
    | 3 => exact congrArg (fun p => p.2.2.2) h

private lemma f4Roots_inj (a b : Fin 48) (h : f4Roots a = f4Roots b) : a = b := by
  have h1 : f4Vec a = f4Vec b := (f4Roots_eq_iff_vec _ _).mp h
  have h2 := f4Lookup_vec a
  rw [h1, f4Lookup_vec b] at h2
  exact Option.some.inj h2.symm

private lemma f4Lookup_eq_some_of_eq (v : Fin 4 → ℤ) (k : Fin 48) (hk : f4Roots k = v) :
    f4Lookup (v 0, v 1, v 2, v 3) = some k := by
  rw [← hk]; exact f4Lookup_vec k

private lemma f4Roots_norm_sq : ∀ a : Fin 48,
    dot4 (f4Roots a) (f4Roots a) = if a.1 < 24 then 4 else 8 := by decide

private def f4AddVec (a b : Fin 48) : ℤ × ℤ × ℤ × ℤ :=
  (f4Roots a 0 + f4Roots b 0, f4Roots a 1 + f4Roots b 1,
   f4Roots a 2 + f4Roots b 2, f4Roots a 3 + f4Roots b 3)

private def f4LookupAddOk (a b : Fin 48) : Bool :=
  let v := f4AddVec a b
  match f4Lookup v with
  | some k => f4Vec k == v
  | none =>
    let d := v.1 * v.1 + v.2.1 * v.2.1 + v.2.2.1 * v.2.2.1 + v.2.2.2 * v.2.2.2
    d != 4 && d != 8

private lemma f4LookupAddOk_true : ∀ a b : Fin 48, f4LookupAddOk a b = true := by decide

private lemma f4Lookup_add_sound (a b : Fin 48) :
    match f4Lookup (f4AddVec a b) with
    | some k => f4Vec k = f4AddVec a b
    | none => dot4 (f4Roots a + f4Roots b) (f4Roots a + f4Roots b) ≠ 4 ∧
              dot4 (f4Roots a + f4Roots b) (f4Roots a + f4Roots b) ≠ 8 := by
  have h := f4LookupAddOk_true a b
  unfold f4LookupAddOk at h
  dsimp only at h
  cases hl : f4Lookup (f4AddVec a b) with
  | some k =>
    rw [hl] at h
    exact beq_iff_eq.mp h
  | none =>
    rw [hl] at h
    dsimp only at h
    have h' := Bool.and_eq_true_iff.mp h
    have hdot : dot4 (f4Roots a + f4Roots b) (f4Roots a + f4Roots b) =
        (f4AddVec a b).1 * (f4AddVec a b).1 + (f4AddVec a b).2.1 * (f4AddVec a b).2.1 +
        (f4AddVec a b).2.2.1 * (f4AddVec a b).2.2.1 + (f4AddVec a b).2.2.2 * (f4AddVec a b).2.2.2 := by
      rfl
    rw [hdot]
    exact ⟨bne_iff_ne.mp h'.1, bne_iff_ne.mp h'.2⟩

private lemma f4Roots_sum_mem (a b : Fin 48) :
    (∃ k : Fin 48, f4Roots a + f4Roots b = f4Roots k) ↔
    (dot4 (f4Roots a + f4Roots b) (f4Roots a + f4Roots b) = 4 ∨
     dot4 (f4Roots a + f4Roots b) (f4Roots a + f4Roots b) = 8) := by
  constructor
  · rintro ⟨k, hk⟩
    rw [hk, f4Roots_norm_sq k]
    split_ifs <;> simp
  · intro h
    have hs := f4Lookup_add_sound a b
    cases hl : f4Lookup (f4AddVec a b) with
    | none => rw [hl] at hs; rcases h with h | h <;> [exact absurd h hs.1; exact absurd h hs.2]
    | some k =>
      rw [hl] at hs
      exact ⟨k, ((f4Roots_eq_iff_vec _ _).mpr hs).symm⟩

private lemma f4Roots_dot_range : ∀ a b : Fin 48,
    a ≠ b → f4AddVec a b ≠ (0, 0, 0, 0) →
    if a.1 < 24 ∧ b.1 < 24 then
      dot4 (f4Roots a) (f4Roots b) = -2 ∨ dot4 (f4Roots a) (f4Roots b) = 0 ∨
      dot4 (f4Roots a) (f4Roots b) = 2
    else
      dot4 (f4Roots a) (f4Roots b) = -4 ∨ dot4 (f4Roots a) (f4Roots b) = 0 ∨
      dot4 (f4Roots a) (f4Roots b) = 4 := by decide

private def f4NegIdx (a : Fin 48) : Fin 48 :=
  (f4Lookup (-f4Roots a 0, -f4Roots a 1, -f4Roots a 2, -f4Roots a 3)).getD a

private lemma f4Roots_neg_vec : ∀ a : Fin 48, f4AddVec a (f4NegIdx a) = (0, 0, 0, 0) := by decide

private lemma f4Roots_neg_spec (a : Fin 48) : f4Roots a + f4Roots (f4NegIdx a) = 0 :=
  (f4Roots_eq_iff_vec _ _).mpr (f4Roots_neg_vec a)

private lemma f4NegIdx_unique (a b : Fin 48) (h : f4Roots a + f4Roots b = 0) :
    b = f4NegIdx a := by
  have h1 := f4Roots_neg_spec a
  have heq : f4Roots b = f4Roots (f4NegIdx a) := by
    funext c
    have hc := congrFun h c
    have hc1 := congrFun h1 c
    simp only [Pi.add_apply, Pi.zero_apply] at hc hc1
    omega
  exact f4Roots_inj b (f4NegIdx a) heq

private lemma f4SC_diag : ∀ i k : Fin 52, f4SC i i k = 0 := by
  intro i k; simp only [f4SC]; split_ifs <;> rfl

private lemma f4CorootMod2_neg : ∀ a : Fin 48, ∀ c : Fin 4,
    f4CorootMod2 (f4Roots a) c = f4CorootMod2 (f4Roots (f4NegIdx a)) c := by decide

private lemma f4SC_symm (i j k : Fin 52) : f4SC i j k = f4SC j i k := by
  simp only [f4SC]
  by_cases hi : i.1 < 48
  · by_cases hj : j.1 < 48
    · simp only [hi, hj, ↓reduceDIte]
      by_cases hij : i = j
      · subst hij; simp
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ↓reduceIte]
        have hcomm : f4Roots ⟨j.1, hj⟩ + f4Roots ⟨i.1, hi⟩ =
            f4Roots ⟨i.1, hi⟩ + f4Roots ⟨j.1, hj⟩ := add_comm _ _
        rw [hcomm]
        by_cases hsum : f4Roots ⟨i.1, hi⟩ + f4Roots ⟨j.1, hj⟩ = 0
        · simp only [hsum, ↓reduceIte]
          by_cases hk : 48 ≤ k.1
          · simp only [hk, ↓reduceDIte]
            have hneg := f4NegIdx_unique ⟨i.1, hi⟩ ⟨j.1, hj⟩ hsum
            rw [hneg]
            exact f4CorootMod2_neg ⟨i.1, hi⟩ _
          · simp [hk]
        · simp only [hsum, ↓reduceIte]
          by_cases hk : k.1 < 48
          · simp only [hk, ↓reduceDIte]
            congr 1; apply propext; tauto
          · simp [hk]
    · simp [hi, hj]
  · by_cases hj : j.1 < 48
    · simp [hi, hj]
    · simp [hi, hj]

private lemma f4SC_skew (i j k : Fin 52) : f4SC i j k + f4SC j i k = 0 := by
  rw [f4SC_symm j i k]; exact zmod2_add_self _

/-- Dot-product formula for `N(a, b)` in `F₄` over `ZMod 2`. -/
private def f4NVal (na nb nab : ℤ) : ZMod 2 :=
  if nab = 4 ∨ (nab = 8 ∧ (na = 8 ∨ nb = 8)) then 1 else 0

private def f4JacTerm (na nb nc ab bc ca : ℤ) : ZMod 2 :=
  let nbc := nb + nc + 2 * bc
  let nd := na + nb + nc + 2 * (ab + bc + ca)
  f4NVal nb nc nbc * f4NVal na nbc nd

private def f4DotOk (na nb ab : ℤ) : Bool :=
  if na = 4 ∧ nb = 4 then (ab == -2 || ab == 0 || ab == 2)
  else (ab == -4 || ab == 0 || ab == 4)

/-- 36-case pure dot-product Jacobi identity for 3 roots of `F₄` in characteristic 2. -/
private lemma f4Jac_dot_identity :
    ∀ na ∈ ([4, 8] : List ℤ), ∀ nb ∈ ([4, 8] : List ℤ), ∀ nc ∈ ([4, 8] : List ℤ),
    ∀ ab ∈ ([-4, -2, 0, 2, 4] : List ℤ),
    ∀ bc ∈ ([-4, -2, 0, 2, 4] : List ℤ),
    ∀ ca ∈ ([-4, -2, 0, 2, 4] : List ℤ),
    f4DotOk na nb ab = true → f4DotOk nb nc bc = true → f4DotOk nc na ca = true →
    (na + nb + nc + 2 * (ab + bc + ca) = 4 ∨ na + nb + nc + 2 * (ab + bc + ca) = 8) →
    f4JacTerm na nb nc ab bc ca +
    f4JacTerm nb nc na bc ca ab +
    f4JacTerm nc na nb ca ab bc = 0 := by decide

private lemma f4SC_roots_eq_f4NVal (a b k : Fin 48)
    (hab : a ≠ b) (hsum : f4Roots a + f4Roots b = f4Roots k) :
    f4SC ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ ⟨k.1, by omega⟩ =
      f4NVal (dot4 (f4Roots a) (f4Roots a)) (dot4 (f4Roots b) (f4Roots b))
        (dot4 (f4Roots a + f4Roots b) (f4Roots a + f4Roots b)) := by
  have hne0 : f4Roots a + f4Roots b ≠ 0 := by
    rw [hsum]
    intro h0
    have hsq := f4Roots_norm_sq k
    rw [h0] at hsq
    simp [dot4] at hsq
    split_ifs at hsq <;> omega
  have hab' : (⟨a.1, by omega⟩ : Fin 52) ≠ ⟨b.1, by omega⟩ := fun h => by
    apply hab; exact Fin.ext (congrArg (fun x : Fin 52 => x.1) h)
  have hk0 : f4Roots k ≠ 0 := by rw [← hsum]; exact hne0
  simp only [f4SC, a.2, b.2, k.2, ↓reduceDIte, hab', ↓reduceIte, hsum, hk0, true_and, f4NVal]
  have ha := f4Roots_norm_sq a
  have hb := f4Roots_norm_sq b
  have hk := f4Roots_norm_sq k
  rw [ha, hb, hk]
  by_cases ha24 : a.1 < 24 <;> by_cases hb24 : b.1 < 24 <;> by_cases hk24 : k.1 < 24 <;>
    simp [ha24, hb24, hk24, Nat.not_le.mpr, Nat.le_of_not_lt]

private lemma f4SC_triple_sum_eq_jacTerm (i j l m : Fin 48)
    (hjl : j ≠ l) (hjl0 : f4Roots j + f4Roots l ≠ 0)
    (hsum : f4Roots i + f4Roots j + f4Roots l = f4Roots m) :
    (∑ r : Fin 52,
      f4SC ⟨i.1, by omega⟩ r ⟨m.1, by omega⟩ *
      f4SC ⟨j.1, by omega⟩ ⟨l.1, by omega⟩ r) =
    f4JacTerm (dot4 (f4Roots i) (f4Roots i)) (dot4 (f4Roots j) (f4Roots j))
      (dot4 (f4Roots l) (f4Roots l))
      (dot4 (f4Roots i) (f4Roots j)) (dot4 (f4Roots j) (f4Roots l))
      (dot4 (f4Roots l) (f4Roots i)) := by
  have hjl' : (⟨j.1, by omega⟩ : Fin 52) ≠ ⟨l.1, by omega⟩ := fun h => by
    apply hjl; exact Fin.ext (congrArg (fun x : Fin 52 => x.1) h)
  have hnbc : dot4 (f4Roots j + f4Roots l) (f4Roots j + f4Roots l) =
      dot4 (f4Roots j) (f4Roots j) + dot4 (f4Roots l) (f4Roots l) +
      2 * dot4 (f4Roots j) (f4Roots l) := dot4_sum_sq _ _
  have hnd : dot4 (f4Roots m) (f4Roots m) =
      dot4 (f4Roots i) (f4Roots i) + dot4 (f4Roots j) (f4Roots j) +
      dot4 (f4Roots l) (f4Roots l) +
      2 * (dot4 (f4Roots i) (f4Roots j) + dot4 (f4Roots j) (f4Roots l) +
           dot4 (f4Roots l) (f4Roots i)) := by
    rw [← hsum]; exact dot4_sum3_sq _ _ _
  by_cases hex : ∃ r0 : Fin 48, f4Roots j + f4Roots l = f4Roots r0
  · rcases hex with ⟨r0, hr0⟩
    have hr0_ne_i : i ≠ r0 := by
      intro heq; subst heq
      have h2i : f4Roots m = f4Roots i + f4Roots i := by
        rw [← hsum, add_assoc, hr0]
      have hsq_m := f4Roots_norm_sq m
      have hsq_i := f4Roots_norm_sq i
      rw [h2i, dot4_sum_sq] at hsq_m
      split_ifs at hsq_m hsq_i <;> omega
    rw [Finset.sum_eq_single (⟨r0.1, by omega⟩ : Fin 52)]
    · have h1 := f4SC_roots_eq_f4NVal j l r0 hjl hr0
      have hsum2 : f4Roots i + f4Roots r0 = f4Roots m := by
        rw [← hr0, ← add_assoc, hsum]
      have h2 := f4SC_roots_eq_f4NVal i r0 m hr0_ne_i hsum2
      rw [h1, h2, f4JacTerm, ← hnbc, ← hnd, hr0, hsum2]
      exact mul_comm _ _
    · intro r _ hrne
      have hzero : f4SC ⟨j.1, by omega⟩ ⟨l.1, by omega⟩ r = 0 := by
        simp only [f4SC, j.2, l.2, ↓reduceDIte, hjl', ↓reduceIte, hjl0]
        split_ifs with hr48 heq
        · exfalso
          have hval : r0 = ⟨r.1, hr48⟩ := f4Roots_inj _ _ (hr0.symm.trans heq.1)
          exact hrne (Fin.ext (congrArg Fin.val hval).symm)
        · rfl
        · rfl
      rw [hzero, mul_zero]
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · have hLHS :
        (∑ r : Fin 52,
          f4SC ⟨i.1, by omega⟩ r ⟨m.1, by omega⟩ *
          f4SC ⟨j.1, by omega⟩ ⟨l.1, by omega⟩ r) = 0 := by
      refine Finset.sum_eq_zero fun r _ => ?_
      have hzero : f4SC ⟨j.1, by omega⟩ ⟨l.1, by omega⟩ r = 0 := by
        simp only [f4SC, j.2, l.2, ↓reduceDIte, hjl', ↓reduceIte, hjl0]
        split_ifs with hr48 heq
        · exact absurd ⟨⟨r.1, hr48⟩, heq.1⟩ hex
        · rfl
        · rfl
      rw [hzero, mul_zero]
    rw [hLHS]
    have hnot : ¬ (dot4 (f4Roots j + f4Roots l) (f4Roots j + f4Roots l) = 4 ∨
                   dot4 (f4Roots j + f4Roots l) (f4Roots j + f4Roots l) = 8) :=
      fun h => hex ((f4Roots_sum_mem j l).mpr h)
    simp only [f4JacTerm, f4NVal, ← hnbc]
    have hcond : ¬ (dot4 (f4Roots j + f4Roots l) (f4Roots j + f4Roots l) = 4 ∨
        dot4 (f4Roots j + f4Roots l) (f4Roots j + f4Roots l) = 8 ∧
        (dot4 (f4Roots j) (f4Roots j) = 8 ∨ dot4 (f4Roots l) (f4Roots l) = 8)) := by
      rintro (h | ⟨h, _⟩)
      · exact hnot (Or.inl h)
      · exact hnot (Or.inr h)
    simp [hcond]

/-- Fast O(1) structure-constant evaluator on roots (for `decide` on 2-quantifier lemmas). -/
private def f4RootN (a b k : Fin 48) : ZMod 2 :=
  if a = b then 0
  else if f4AddVec a b = f4Vec k ∧ ¬ (a.1 < 24 ∧ b.1 < 24 ∧ 24 ≤ k.1) then 1 else 0

private lemma f4SC_root_eq_f4RootN (a b k : Fin 48) (hab0 : f4Roots a + f4Roots b ≠ 0) :
    f4SC ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ ⟨k.1, by omega⟩ = f4RootN a b k := by
  by_cases hab : a = b
  · subst hab; simp [f4SC, f4RootN]
  · have hab' : (⟨a.1, by omega⟩ : Fin 52) ≠ ⟨b.1, by omega⟩ := fun h =>
      hab (Fin.ext (congrArg (fun x : Fin 52 => x.1) h))
    simp only [f4SC, a.2, b.2, k.2, ↓reduceDIte, hab', ↓reduceIte, hab0, f4RootN, hab]
    have heq : (f4Roots a + f4Roots b = f4Roots k) ↔ f4AddVec a b = f4Vec k :=
      f4Roots_eq_iff_vec _ _
    simp [heq]

private def f4CorootJacOk (i j : Fin 48) : Bool :=
  match f4Lookup (-(f4Roots i 0 + f4Roots j 0), -(f4Roots i 1 + f4Roots j 1),
                  -(f4Roots i 2 + f4Roots j 2), -(f4Roots i 3 + f4Roots j 3)) with
  | none => true
  | some l =>
    (List.finRange 4).all fun c =>
      (f4CorootMod2 (f4Roots i) c * f4RootN j l (f4NegIdx i) +
       f4CorootMod2 (f4Roots j) c * f4RootN l i (f4NegIdx j) +
       f4CorootMod2 (f4Roots l) c * f4RootN i j (f4NegIdx l)) == (0 : ZMod 2)

private lemma f4CorootJacOk_true : ∀ i j : Fin 48, f4CorootJacOk i j = true := by decide

private lemma f4SC_jacobi_coroot_check (i j : Fin 48) (c : Fin 4) :
    match f4Lookup (-(f4Roots i 0 + f4Roots j 0), -(f4Roots i 1 + f4Roots j 1),
                    -(f4Roots i 2 + f4Roots j 2), -(f4Roots i 3 + f4Roots j 3)) with
    | none => True
    | some l =>
      f4CorootMod2 (f4Roots i) c * f4RootN j l (f4NegIdx i) +
      f4CorootMod2 (f4Roots j) c * f4RootN l i (f4NegIdx j) +
      f4CorootMod2 (f4Roots l) c * f4RootN i j (f4NegIdx l) = 0 := by
  have h := f4CorootJacOk_true i j
  unfold f4CorootJacOk at h
  cases hl : f4Lookup (-(f4Roots i 0 + f4Roots j 0), -(f4Roots i 1 + f4Roots j 1),
                       -(f4Roots i 2 + f4Roots j 2), -(f4Roots i 3 + f4Roots j 3)) with
  | none => trivial
  | some l =>
    rw [hl] at h
    exact beq_iff_eq.mp (List.all_eq_true.mp h c (List.mem_finRange c))

private def f4CartanFast (a : Fin 48) (c : Fin 4) : ZMod 2 :=
  ((2 * dot4 (f4Roots a) (f4Simple c) / dot4 (f4Simple c) (f4Simple c) : ℤ) : ZMod 2)

private def f4OppJacOk (i j : Fin 48) : Bool :=
  let l := f4NegIdx j
  if i == j || i == l then true
  else
    let s1 := (List.finRange 4).foldl (fun acc c =>
      acc + f4CartanFast i c * f4CorootMod2 (f4Roots j) c) (0 : ZMod 2)
    let s2 := match f4Lookup (f4AddVec l i) with
      | some r => f4RootN j r i * f4RootN l i r
      | none => 0
    let s3 := match f4Lookup (f4AddVec i j) with
      | some r => f4RootN l r i * f4RootN i j r
      | none => 0
    (s1 + s2 + s3) == (0 : ZMod 2)

private lemma f4OppJacOk_true : ∀ i j : Fin 48, f4OppJacOk i j = true := by decide

private lemma f4SC_jacobi_opp_check (i j : Fin 48) (h1 : i ≠ j) (h2 : i ≠ f4NegIdx j) :
    let l := f4NegIdx j
    let s1 := (List.finRange 4).foldl (fun acc c =>
      acc + f4CartanFast i c * f4CorootMod2 (f4Roots j) c) (0 : ZMod 2)
    let s2 := match f4Lookup (f4AddVec l i) with
      | some r => f4RootN j r i * f4RootN l i r
      | none => 0
    let s3 := match f4Lookup (f4AddVec i j) with
      | some r => f4RootN l r i * f4RootN i j r
      | none => 0
    s1 + s2 + s3 = 0 := by
  have h := f4OppJacOk_true i j
  unfold f4OppJacOk at h
  have hb1 : (i == j) = false := beq_false_of_ne h1
  have hb2 : (i == f4NegIdx j) = false := beq_false_of_ne h2
  simp only [hb1, hb2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at h
  exact beq_iff_eq.mp h

private lemma f4Cartan_add_roots (c : Fin 4) (a b k : Fin 48)
    (h : f4Roots a + f4Roots b = f4Roots k) :
    f4CartanFast k c = f4CartanFast a c + f4CartanFast b c := by
  have hdiv : ∀ (d : Fin 4) (r : Fin 48),
      dot4 (f4Simple d) (f4Simple d) ∣ 2 * dot4 (f4Roots r) (f4Simple d) := by decide
  simp only [f4CartanFast]
  rw [← h, dot4_add_left, mul_add, Int.add_ediv_of_dvd_left (hdiv c a), Int.cast_add]

private lemma f4Cartan_neg_roots (c : Fin 4) (a b : Fin 48)
    (h : f4Roots a + f4Roots b = 0) :
    f4CartanFast a c = f4CartanFast b c := by
  have hdiv : ∀ (d : Fin 4) (r : Fin 48),
      dot4 (f4Simple d) (f4Simple d) ∣ 2 * dot4 (f4Roots r) (f4Simple d) := by decide
  have hb : f4Roots b = -f4Roots a := eq_neg_of_add_eq_zero_right h
  simp only [f4CartanFast]
  rw [hb, dot4_neg_left, mul_neg, Int.neg_ediv_of_dvd (hdiv c a), Int.cast_neg]
  have hneg : ∀ z : ZMod 2, z = -z := by decide
  exact hneg _

private lemma f4SC_jacobi_1coroot (c : Fin 4) (i j : Fin 48) (m : Fin 52) :
    let h : Fin 52 := ⟨48 + c.1, by omega⟩
    let i' : Fin 52 := ⟨i.1, by omega⟩
    let j' : Fin 52 := ⟨j.1, by omega⟩
    (∑ r : Fin 52, f4SC h r m * f4SC i' j' r) +
    (∑ r : Fin 52, f4SC i' r m * f4SC j' h r) +
    (∑ r : Fin 52, f4SC j' r m * f4SC h i' r) = 0 := by
  intro h i' j'
  have h1 : (∑ r : Fin 52, f4SC h r m * f4SC i' j' r) = f4SC h m m * f4SC i' j' m := by
    rw [Finset.sum_eq_single m]
    · intro r _ hrm
      have : f4SC h r m = 0 := by
        simp only [f4SC, h, show ¬ (48 + c.1 < 48) by omega, ↓reduceDIte]
        split_ifs with hr hmr
        · exact absurd hmr.symm hrm
        · rfl
        · rfl
      rw [this, zero_mul]
    · intro hm; exact absurd (Finset.mem_univ m) hm
  have h2 : (∑ r : Fin 52, f4SC i' r m * f4SC j' h r) = f4SC i' j' m * f4SC j' h j' := by
    rw [Finset.sum_eq_single j']
    · intro r _ hrj
      have : f4SC j' h r = 0 := by
        simp only [f4SC, j', h, j.2, show ¬ (48 + c.1 < 48) by omega, ↓reduceDIte]
        rw [if_neg hrj]
      rw [this, mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j') hj
  have h3 : (∑ r : Fin 52, f4SC j' r m * f4SC h i' r) = f4SC j' i' m * f4SC h i' i' := by
    rw [Finset.sum_eq_single i']
    · intro r _ hri
      have : f4SC h i' r = 0 := by
        simp only [f4SC, h, i', i.2, show ¬ (48 + c.1 < 48) by omega, ↓reduceDIte]
        rw [if_neg hri]
      rw [this, mul_zero]
    · intro hi; exact absurd (Finset.mem_univ i') hi
  rw [h1, h2, h3, f4SC_symm j' i' m, f4SC_symm j' h j']
  have hfac : f4SC h m m * f4SC i' j' m + f4SC i' j' m * f4SC h j' j' +
      f4SC i' j' m * f4SC h i' i' =
      (f4SC h m m + f4SC h j' j' + f4SC h i' i') * f4SC i' j' m := by
    rw [mul_comm (f4SC i' j' m) (f4SC h j' j'), mul_comm (f4SC i' j' m) (f4SC h i' i'),
        ← add_mul, ← add_mul]
  rw [hfac]
  by_cases hnz : f4SC i' j' m = 0
  · rw [hnz, mul_zero]
  · by_cases hsum0 : f4Roots i + f4Roots j = 0
    · have hm48 : ¬ m.1 < 48 := by
        intro hm
        apply hnz
        simp only [f4SC, i', j', i.2, j.2, ↓reduceDIte, Fin.eta, hsum0,
          show ¬ 48 ≤ m.1 by omega, ↓reduceIte]
        split_ifs <;> rfl
      have hmm : f4SC h m m = 0 := by
        simp only [f4SC, h, show ¬ (48 + c.1 < 48) by omega, hm48, ↓reduceDIte]
      have hji : f4SC h i' i' = f4SC h j' j' := by
        simp only [f4SC, h, i', j', i.2, j.2, show ¬ (48 + c.1 < 48) by omega, ↓reduceDIte, ↓reduceIte]
        have hsub : (⟨48 + c.1 - 48, by omega⟩ : Fin 4) = c := Fin.ext (by simp)
        rw [hsub]
        exact f4Cartan_neg_roots c i j hsum0
      rw [hmm, zero_add, hji, zmod2_add_self, zero_mul]
    · have hm48 : m.1 < 48 := by
        by_contra hm
        apply hnz
        simp only [f4SC, i', j', i.2, j.2, ↓reduceDIte, Fin.eta, hsum0, hm, ↓reduceIte]
        split_ifs <;> rfl
      have hsum : f4Roots i + f4Roots j = f4Roots ⟨m.1, hm48⟩ := by
        by_contra hne
        apply hnz
        simp only [f4SC, i', j', i.2, j.2, ↓reduceDIte, Fin.eta, hsum0, hm48, hne,
          false_and, ↓reduceIte]
        split_ifs <;> rfl
      have hadd : f4SC h m m = f4SC h i' i' + f4SC h j' j' := by
        simp only [f4SC, h, i', j', i.2, j.2, hm48, show ¬ (48 + c.1 < 48) by omega, ↓reduceDIte,
          ↓reduceIte]
        have hsub : (⟨48 + c.1 - 48, by omega⟩ : Fin 4) = c := Fin.ext (by simp)
        rw [hsub]
        exact f4Cartan_add_roots c i j ⟨m.1, hm48⟩ hsum
      rw [hadd, add_assoc (f4SC h i' i') (f4SC h j' j') (f4SC h j' j'), zmod2_add_self,
          add_zero, zmod2_add_self, zero_mul]

private lemma f4SC_jacobi_3roots (i j l : Fin 48) (m : Fin 52) :
    let i' : Fin 52 := ⟨i.1, by omega⟩
    let j' : Fin 52 := ⟨j.1, by omega⟩
    let l' : Fin 52 := ⟨l.1, by omega⟩
    (∑ r : Fin 52, f4SC i' r m * f4SC j' l' r) +
    (∑ r : Fin 52, f4SC j' r m * f4SC l' i' r) +
    (∑ r : Fin 52, f4SC l' r m * f4SC i' j' r) = 0 := by
  intro i' j' l'
  have hpair_eq : ∀ a b : Fin 52,
      (∑ r : Fin 52, f4SC a r m * f4SC b b r) +
      (∑ r : Fin 52, f4SC b r m * f4SC b a r) +
      (∑ r : Fin 52, f4SC b r m * f4SC a b r) = 0 := by
    intro a b
    have h1 : (∑ r : Fin 52, f4SC a r m * f4SC b b r) = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [f4SC_diag, mul_zero]
    rw [h1, zero_add]
    have h2 : (∑ r : Fin 52, f4SC b r m * f4SC b a r) =
        ∑ r : Fin 52, f4SC b r m * f4SC a b r :=
      Finset.sum_congr rfl fun r _ => by rw [f4SC_symm b a r]
    rw [h2]
    exact zmod2_add_self _
  by_cases hjl : j = l
  · subst hjl; exact hpair_eq i' j'
  by_cases hij : i = j
  · subst hij
    have h0 := hpair_eq l' i'
    have h1 : (∑ r : Fin 52, f4SC l' r m * f4SC i' i' r) = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [f4SC_diag, mul_zero]
    rw [h1, add_zero]
    have h2 : (∑ r : Fin 52, f4SC i' r m * f4SC i' l' r) =
        ∑ r : Fin 52, f4SC i' r m * f4SC l' i' r :=
      Finset.sum_congr rfl fun r _ => by rw [f4SC_symm i' l' r]
    rw [h2]; exact zmod2_add_self _
  by_cases hli : l = i
  · subst hli
    have h1 : (∑ r : Fin 52, f4SC j' r m * f4SC l' l' r) = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [f4SC_diag, mul_zero]
    rw [h1, add_zero]
    have h2 : (∑ r : Fin 52, f4SC l' r m * f4SC j' l' r) =
        ∑ r : Fin 52, f4SC l' r m * f4SC l' j' r :=
      Finset.sum_congr rfl fun r _ => by rw [f4SC_symm j' l' r]
    rw [h2]; exact zmod2_add_self _
  -- Now i, j, l are pairwise distinct
  by_cases hm48 : m.1 < 48
  · -- Output m is a root
    have hopp : ∀ a b c : Fin 48, a ≠ b → b ≠ c → c ≠ a → f4Roots b + f4Roots c = 0 →
        let a' : Fin 52 := ⟨a.1, by omega⟩
        let b' : Fin 52 := ⟨b.1, by omega⟩
        let c' : Fin 52 := ⟨c.1, by omega⟩
        (∑ r : Fin 52, f4SC a' r m * f4SC b' c' r) +
        (∑ r : Fin 52, f4SC b' r m * f4SC c' a' r) +
        (∑ r : Fin 52, f4SC c' r m * f4SC a' b' r) = 0 := by
      intro a b c hab hbc hca hbc0 a' b' c'
      have hc_eq : c = f4NegIdx b := f4NegIdx_unique b c hbc0
      have hca0 : f4Roots c + f4Roots a ≠ 0 := fun h => by
        have := f4NegIdx_unique c a h
        have hcb := f4NegIdx_unique c b (by rw [add_comm]; exact hbc0)
        exact hab (this.trans hcb.symm)
      have hab0 : f4Roots a + f4Roots b ≠ 0 := fun h => by
        have := f4NegIdx_unique b a (by rw [add_comm]; exact h)
        exact hca (hc_eq.trans this.symm)
      have hbc' : b' ≠ c' := fun h => hbc (Fin.ext (congrArg (fun x : Fin 52 => x.1) h))
      by_cases hma : m = a'
      · rw [hma]
        have hS1 : (∑ r : Fin 52, f4SC a' r a' * f4SC b' c' r) =
            (List.finRange 4).foldl (fun acc d =>
              acc + f4CartanFast a d * f4CorootMod2 (f4Roots b) d) (0 : ZMod 2) := by
          have hsub : ∀ r : Fin 52, r.1 < 48 → f4SC b' c' r = 0 := by
            intro r hr
            simp only [f4SC, b', c', b.2, c.2, ↓reduceDIte, hbc', ↓reduceIte, hbc0,
              show ¬ 48 ≤ r.1 by omega]
          have hsum4 : (∑ r : Fin 52, f4SC a' r a' * f4SC b' c' r) =
              ∑ d : Fin 4, f4CartanFast a d * f4CorootMod2 (f4Roots b) d := by
            rw [← Finset.sum_subset (Finset.subset_univ
              (Finset.image (fun d : Fin 4 => (⟨48 + d.1, by omega⟩ : Fin 52)) Finset.univ))]
            · rw [Finset.sum_image]
              · refine Finset.sum_congr rfl fun d _ => ?_
                have hsc1 : f4SC a' ⟨48 + d.1, by omega⟩ a' = f4CartanFast a d := by
                  simp only [f4SC, a', a.2, show ¬ (48 + d.1 < 48) by omega, ↓reduceDIte, ↓reduceIte,
                    f4CartanFast]
                  have hsub : (⟨48 + d.1 - 48, by omega⟩ : Fin 4) = d := Fin.ext (by simp)
                  rw [hsub]
                have hsc2 : f4SC b' c' ⟨48 + d.1, by omega⟩ = f4CorootMod2 (f4Roots b) d := by
                  simp only [f4SC, b', c', b.2, c.2, ↓reduceDIte, hbc', ↓reduceIte, hbc0,
                    show 48 ≤ 48 + d.1 by omega]
                  have hsub : (⟨48 + d.1 - 48, by omega⟩ : Fin 4) = d := Fin.ext (by simp)
                  rw [hsub]
                rw [hsc1, hsc2]
              · intro d₁ _ d₂ _ h; exact Fin.ext (by have := congrArg (fun x : Fin 52 => x.1) h; dsimp only at this; omega)
            · intro r _ hr
              have hr48 : r.1 < 48 := by
                by_contra hge
                apply hr
                exact Finset.mem_image.mpr ⟨⟨r.1 - 48, by omega⟩, Finset.mem_univ _,
                  Fin.ext (by simp; omega)⟩
              rw [hsub r hr48, mul_zero]
          have hfold : (List.finRange 4).foldl
              (fun acc d => acc + f4CartanFast a d * f4CorootMod2 (f4Roots b) d) (0 : ZMod 2) =
              0 + f4CartanFast a 0 * f4CorootMod2 (f4Roots b) 0 +
              f4CartanFast a 1 * f4CorootMod2 (f4Roots b) 1 +
              f4CartanFast a 2 * f4CorootMod2 (f4Roots b) 2 +
              f4CartanFast a 3 * f4CorootMod2 (f4Roots b) 3 := rfl
          rw [hsum4, my_fin4_sum, hfold, zero_add]
        have hS_root : ∀ u v w : Fin 48, f4Roots v + f4Roots w ≠ 0 →
            f4Roots u + f4Roots v + f4Roots w = f4Roots a →
            (∑ r : Fin 52, f4SC ⟨u.1, by omega⟩ r a' * f4SC ⟨v.1, by omega⟩ ⟨w.1, by omega⟩ r) =
            match f4Lookup (f4AddVec v w) with
            | some r0 => f4RootN u r0 a * f4RootN v w r0
            | none => 0 := by
          intro u v w hvw0 huvw
          have hs := f4Lookup_add_sound v w
          cases hl : f4Lookup (f4AddVec v w) with
          | none =>
            rw [hl] at hs
            refine Finset.sum_eq_zero fun r _ => ?_
            have hzero : f4SC ⟨v.1, by omega⟩ ⟨w.1, by omega⟩ r = 0 := by
              simp only [f4SC, v.2, w.2, ↓reduceDIte, Fin.eta, hvw0, ↓reduceIte]
              by_cases hvw : (⟨v.1, by omega⟩ : Fin 52) = ⟨w.1, by omega⟩
              · simp only [hvw, ↓reduceIte]
              · simp only [hvw, ↓reduceIte]
                by_cases hr48 : r.1 < 48
                · simp only [hr48, ↓reduceDIte]
                  by_cases heq : f4Roots v + f4Roots w = f4Roots ⟨r.1, hr48⟩ ∧
                      ¬(v.1 < 24 ∧ w.1 < 24 ∧ 24 ≤ r.1)
                  · exfalso
                    have hex : ∃ k : Fin 48, f4Roots v + f4Roots w = f4Roots k := ⟨⟨r.1, hr48⟩, heq.1⟩
                    have hmem := (f4Roots_sum_mem v w).mp hex
                    rcases hmem with h | h <;> [exact hs.1 h; exact hs.2 h]
                  · simp only [heq, ↓reduceIte]
                · simp only [hr48, ↓reduceDIte]
            rw [hzero, mul_zero]
          | some r0 =>
            rw [hl] at hs
            have hr0 : f4Roots v + f4Roots w = f4Roots r0 :=
              ((f4Roots_eq_iff_vec _ _).mpr hs).symm
            have hur0 : f4Roots u + f4Roots r0 ≠ 0 := by
              rw [← hr0, ← add_assoc, huvw]
              intro h0
              have hsq := f4Roots_norm_sq a
              rw [h0] at hsq; simp [dot4] at hsq; split_ifs at hsq <;> omega
            rw [Finset.sum_eq_single (⟨r0.1, by omega⟩ : Fin 52)]
            · rw [f4SC_root_eq_f4RootN u r0 a hur0, f4SC_root_eq_f4RootN v w r0 hvw0]
            · intro r _ hrne
              have hzero : f4SC ⟨v.1, by omega⟩ ⟨w.1, by omega⟩ r = 0 := by
                simp only [f4SC, v.2, w.2, ↓reduceDIte, Fin.eta, hvw0, ↓reduceIte]
                by_cases hvw : (⟨v.1, by omega⟩ : Fin 52) = ⟨w.1, by omega⟩
                · simp only [hvw, ↓reduceIte]
                · simp only [hvw, ↓reduceIte]
                  by_cases hr48 : r.1 < 48
                  · simp only [hr48, ↓reduceDIte]
                    by_cases heq : f4Roots v + f4Roots w = f4Roots ⟨r.1, hr48⟩ ∧
                        ¬(v.1 < 24 ∧ w.1 < 24 ∧ 24 ≤ r.1)
                    · exfalso
                      have := f4Roots_inj r0 ⟨r.1, hr48⟩ (hr0.symm.trans heq.1)
                      exact hrne (Fin.ext (congrArg (fun x : Fin 48 => x.1) this).symm)
                    · simp only [heq, ↓reduceIte]
                  · simp only [hr48, ↓reduceDIte]
              rw [hzero, mul_zero]
            · intro h; exact absurd (Finset.mem_univ _) h
        have hS2 := hS_root b c a hca0 (by rw [hbc0, zero_add])
        have hS3 := hS_root c a b hab0 (by
          rw [add_comm (f4Roots c) (f4Roots a), add_assoc, add_comm (f4Roots c), hbc0, add_zero])
        rw [hS1, hS2, hS3, hc_eq]
        exact f4SC_jacobi_opp_check a b hab (by rw [← hc_eq]; exact hca.symm)
      · -- m ≠ a': all three terms vanish
        have h1 : (∑ r : Fin 52, f4SC a' r m * f4SC b' c' r) = 0 := by
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hr48 : r.1 < 48
          · have : f4SC b' c' r = 0 := by
              simp only [f4SC, b', c', b.2, c.2, ↓reduceDIte, hbc', ↓reduceIte, hbc0,
                show ¬ 48 ≤ r.1 by omega]
            rw [this, mul_zero]
          · have : f4SC a' r m = 0 := by
              simp only [f4SC, a', a.2, hr48, ↓reduceDIte]
              rw [if_neg hma]
            rw [this, zero_mul]
        have h23 : ∀ u v w : Fin 48, f4Roots v + f4Roots w ≠ 0 →
            f4Roots u + f4Roots v + f4Roots w = f4Roots a →
            (∑ r : Fin 52, f4SC ⟨u.1, by omega⟩ r m * f4SC ⟨v.1, by omega⟩ ⟨w.1, by omega⟩ r) = 0 := by
          intro u v w hvw0 huvw
          refine Finset.sum_eq_zero fun r _ => ?_
          by_cases hr48 : r.1 < 48
          · by_cases hvw_r : f4Roots v + f4Roots w = f4Roots ⟨r.1, hr48⟩
            · have : f4SC ⟨u.1, by omega⟩ r m = 0 := by
                simp only [f4SC, u.2, hr48, hm48, ↓reduceDIte, Fin.eta,
                  show ¬ 48 ≤ m.1 by omega]
                by_cases hur : (⟨u.1, by omega⟩ : Fin 52) = r
                · simp only [hur, ↓reduceIte]
                · simp only [hur, ↓reduceIte]
                  by_cases hsum0 : f4Roots u + f4Roots ⟨r.1, hr48⟩ = 0
                  · simp only [hsum0, ↓reduceIte]
                  · simp only [hsum0, ↓reduceIte]
                    by_cases heq : f4Roots u + f4Roots ⟨r.1, hr48⟩ = f4Roots ⟨m.1, hm48⟩ ∧
                        ¬(u.1 < 24 ∧ r.1 < 24 ∧ 24 ≤ m.1)
                    · exfalso
                      have hma' : f4Roots a = f4Roots ⟨m.1, hm48⟩ := by
                        rw [← huvw, add_assoc, hvw_r]; exact heq.1
                      have := f4Roots_inj a ⟨m.1, hm48⟩ hma'
                      exact hma (Fin.ext (congrArg (fun x : Fin 48 => x.1) this).symm)
                    · simp only [heq, ↓reduceIte]
              rw [this, zero_mul]
            · have : f4SC ⟨v.1, by omega⟩ ⟨w.1, by omega⟩ r = 0 := by
                simp only [f4SC, v.2, w.2, ↓reduceDIte, Fin.eta, hvw0, hr48, hvw_r,
                  false_and, ↓reduceIte]
                split_ifs <;> rfl
              rw [this, mul_zero]
          · have : f4SC ⟨v.1, by omega⟩ ⟨w.1, by omega⟩ r = 0 := by
              simp only [f4SC, v.2, w.2, ↓reduceDIte, Fin.eta, hvw0, hr48, ↓reduceIte]
              split_ifs <;> rfl
            rw [this, mul_zero]
        rw [h1, h23 b c a hca0 (by rw [hbc0, zero_add]),
            h23 c a b hab0 (by
              rw [add_comm (f4Roots c) (f4Roots a), add_assoc, add_comm (f4Roots c), hbc0, add_zero])]
        simp
    by_cases hjl0 : f4Roots j + f4Roots l = 0
    · exact hopp i j l hij hjl hli hjl0
    by_cases hli0 : f4Roots l + f4Roots i = 0
    · have h0 := hopp j l i hjl hli hij hli0
      rw [← h0, add_assoc (∑ r, f4SC i' r m * f4SC j' l' r), add_comm (∑ r, f4SC i' r m * f4SC j' l' r)]
    by_cases hij0 : f4Roots i + f4Roots j = 0
    · have h0 := hopp l i j hli hij hjl hij0
      rw [← h0, add_comm ((∑ r, f4SC i' r m * f4SC j' l' r) + _), add_assoc]
    -- No pair sums to 0: check if r_i + r_j + r_l = r_m
    let m0 : Fin 48 := ⟨m.1, hm48⟩
    by_cases hsum : f4Roots i + f4Roots j + f4Roots l = f4Roots m0
    · have h1 := f4SC_triple_sum_eq_jacTerm i j l m0 hjl hjl0 hsum
      have hsum2 : f4Roots j + f4Roots l + f4Roots i = f4Roots m0 := by
        rw [← hsum, add_assoc (f4Roots i), add_comm (f4Roots i)]
      have hsum3 : f4Roots l + f4Roots i + f4Roots j = f4Roots m0 := by
        rw [← hsum, add_comm (f4Roots i + f4Roots j), ← add_assoc]
      have h2 := f4SC_triple_sum_eq_jacTerm j l i m0 hli hli0 hsum2
      have h3 := f4SC_triple_sum_eq_jacTerm l i j m0 hij hij0 hsum3
      have hm_eq : (⟨m0.1, by omega⟩ : Fin 52) = m := Fin.ext rfl
      rw [hm_eq] at h1 h2 h3
      rw [h1, h2, h3]
      have hni : dot4 (f4Roots i) (f4Roots i) ∈ ([4, 8] : List ℤ) := by
        rw [f4Roots_norm_sq i]; split_ifs <;> simp
      have hnj : dot4 (f4Roots j) (f4Roots j) ∈ ([4, 8] : List ℤ) := by
        rw [f4Roots_norm_sq j]; split_ifs <;> simp
      have hnl : dot4 (f4Roots l) (f4Roots l) ∈ ([4, 8] : List ℤ) := by
        rw [f4Roots_norm_sq l]; split_ifs <;> simp
      have hdot_mem : ∀ a b : Fin 48, a ≠ b → f4Roots a + f4Roots b ≠ 0 →
          dot4 (f4Roots a) (f4Roots b) ∈ ([-4, -2, 0, 2, 4] : List ℤ) ∧
          f4DotOk (dot4 (f4Roots a) (f4Roots a)) (dot4 (f4Roots b) (f4Roots b))
            (dot4 (f4Roots a) (f4Roots b)) = true := by
        intro a b hab hab0
        have hvec0 : f4AddVec a b ≠ (0, 0, 0, 0) := fun h =>
          hab0 ((f4Roots_eq_iff_vec _ _).mpr h)
        have hr := f4Roots_dot_range a b hab hvec0
        have ha := f4Roots_norm_sq a
        have hb := f4Roots_norm_sq b
        rw [ha, hb]
        by_cases hlt : a.1 < 24 ∧ b.1 < 24
        · simp only [hlt] at hr
          simp only [hlt.1, hlt.2, ↓reduceIte, f4DotOk, true_and]
          rcases hr with h | h | h <;> rw [h] <;> decide
        · simp only [hlt, ↓reduceIte] at hr
          have hne : ¬ ((if a.1 < 24 then (4 : ℤ) else 8) = 4 ∧
                        (if b.1 < 24 then (4 : ℤ) else 8) = 4) := by
            split_ifs <;> intro ⟨h1, h2⟩ <;> omega
          simp only [f4DotOk, hne, ↓reduceIte]
          rcases hr with h | h | h <;> rw [h] <;> decide
      have ⟨hij_m, hij_ok⟩ := hdot_mem i j hij hij0
      have ⟨hjl_m, hjl_ok⟩ := hdot_mem j l hjl hjl0
      have ⟨hli_m, hli_ok⟩ := hdot_mem l i hli hli0
      have hnd : dot4 (f4Roots i) (f4Roots i) + dot4 (f4Roots j) (f4Roots j) +
          dot4 (f4Roots l) (f4Roots l) +
          2 * (dot4 (f4Roots i) (f4Roots j) + dot4 (f4Roots j) (f4Roots l) +
               dot4 (f4Roots l) (f4Roots i)) = 4 ∨
          dot4 (f4Roots i) (f4Roots i) + dot4 (f4Roots j) (f4Roots j) +
          dot4 (f4Roots l) (f4Roots l) +
          2 * (dot4 (f4Roots i) (f4Roots j) + dot4 (f4Roots j) (f4Roots l) +
               dot4 (f4Roots l) (f4Roots i)) = 8 := by
        rw [← dot4_sum3_sq, hsum, f4Roots_norm_sq m0]
        split_ifs <;> simp
      exact f4Jac_dot_identity _ hni _ hnj _ hnl _ hij_m _ hjl_m _ hli_m
        hij_ok hjl_ok hli_ok hnd
    · have hzero : ∀ a b c : Fin 48,
          f4Roots b + f4Roots c ≠ 0 → f4Roots a + f4Roots b + f4Roots c ≠ f4Roots m0 →
          (∑ r : Fin 52,
            f4SC ⟨a.1, by omega⟩ r m * f4SC ⟨b.1, by omega⟩ ⟨c.1, by omega⟩ r) = 0 := by
        intro a b c hbc0 habcm
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hr48 : r.1 < 48
        · by_cases hbc_r : f4Roots b + f4Roots c = f4Roots ⟨r.1, hr48⟩
          · have h1 : f4SC ⟨a.1, by omega⟩ r m = 0 := by
              simp only [f4SC, a.2, hr48, hm48, ↓reduceDIte, Fin.eta,
                show ¬ 48 ≤ m.1 by omega]
              by_cases har : (⟨a.1, by omega⟩ : Fin 52) = r
              · simp only [har, ↓reduceIte]
              · simp only [har, ↓reduceIte]
                by_cases hsum0 : f4Roots a + f4Roots ⟨r.1, hr48⟩ = 0
                · simp only [hsum0, ↓reduceIte]
                · simp only [hsum0, ↓reduceIte]
                  by_cases heq : f4Roots a + f4Roots ⟨r.1, hr48⟩ = f4Roots ⟨m.1, hm48⟩ ∧
                      ¬(a.1 < 24 ∧ r.1 < 24 ∧ 24 ≤ m.1)
                  · exfalso
                    apply habcm
                    rw [add_assoc, hbc_r]
                    exact heq.1
                  · simp only [heq, ↓reduceIte]
            rw [h1, zero_mul]
          · have h2 : f4SC ⟨b.1, by omega⟩ ⟨c.1, by omega⟩ r = 0 := by
              simp only [f4SC, b.2, c.2, ↓reduceDIte, Fin.eta, hbc0, hr48, hbc_r,
                false_and, ↓reduceIte]
              split_ifs <;> rfl
            rw [h2, mul_zero]
        · have h2 : f4SC ⟨b.1, by omega⟩ ⟨c.1, by omega⟩ r = 0 := by
            simp only [f4SC, b.2, c.2, ↓reduceDIte, Fin.eta, hbc0, hr48, ↓reduceIte]
            split_ifs <;> rfl
          rw [h2, mul_zero]
      rw [hzero i j l hjl0 hsum,
          hzero j l i hli0 (fun h => hsum (by rw [← h, add_assoc (f4Roots i), add_comm (f4Roots i)])),
          hzero l i j hij0 (fun h => hsum (by rw [← h, add_comm (f4Roots i + f4Roots j), ← add_assoc]))]
      simp
  · -- Output m is a coroot (m >= 48)
    let c : Fin 4 := ⟨m.1 - 48, by omega⟩
    have hm_eq : (⟨48 + c.1, by omega⟩ : Fin 52) = m := Fin.ext (by simp [c]; omega)
    have hterm_cor : ∀ a b d : Fin 48,
        (∑ r : Fin 52, f4SC ⟨a.1, by omega⟩ r m * f4SC ⟨b.1, by omega⟩ ⟨d.1, by omega⟩ r) =
        f4SC ⟨a.1, by omega⟩ ⟨(f4NegIdx a).1, by omega⟩ m *
        f4SC ⟨b.1, by omega⟩ ⟨d.1, by omega⟩ ⟨(f4NegIdx a).1, by omega⟩ := by
      intro a b d
      rw [Finset.sum_eq_single (⟨(f4NegIdx a).1, by omega⟩ : Fin 52)]
      · intro r _ hrne
        have hzero : f4SC ⟨a.1, by omega⟩ r m = 0 := by
          have hma : m ≠ ⟨a.1, by omega⟩ := fun h => hm48 (by rw [h]; exact a.2)
          by_cases hr48 : r.1 < 48
          · simp only [f4SC, a.2, hr48, ↓reduceDIte, Fin.eta, hm48]
            by_cases har : (⟨a.1, by omega⟩ : Fin 52) = r
            · simp only [har, ↓reduceIte]
            · simp only [har, ↓reduceIte]
              by_cases hsum0 : f4Roots a + f4Roots ⟨r.1, hr48⟩ = 0
              · exfalso
                have := f4NegIdx_unique a ⟨r.1, hr48⟩ hsum0
                exact hrne (Fin.ext (congrArg (fun x : Fin 48 => x.1) this))
              · simp only [hsum0, ↓reduceIte]
          · simp only [f4SC, a.2, hr48, ↓reduceDIte, hma, ↓reduceIte]
        rw [hzero, zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [hterm_cor i j l, hterm_cor j l i, hterm_cor l i j]
    by_cases hsum0 : f4Roots i + f4Roots j + f4Roots l = 0
    · have hbd0 : ∀ a b d : Fin 48, f4Roots a + f4Roots b + f4Roots d = 0 →
          f4Roots b + f4Roots d ≠ 0 := by
        intro a b d habd h0
        rw [add_assoc, h0, add_zero] at habd
        have hsq := f4Roots_norm_sq a
        rw [habd] at hsq; simp [dot4] at hsq; split_ifs at hsq <;> omega
      have hcor_eq : ∀ a : Fin 48,
          f4SC ⟨a.1, by omega⟩ ⟨(f4NegIdx a).1, by omega⟩ m = f4CorootMod2 (f4Roots a) c := by
        intro a
        have hne : (⟨a.1, by omega⟩ : Fin 52) ≠ ⟨(f4NegIdx a).1, by omega⟩ := by
          intro h
          have ha : a = f4NegIdx a := Fin.ext (congrArg (fun x : Fin 52 => x.1) h)
          have h0 := f4Roots_neg_spec a
          rw [← ha] at h0
          have hsq := f4Roots_norm_sq a
          have h2 : dot4 (f4Roots a + f4Roots a) (f4Roots a + f4Roots a) = 0 := by
            rw [h0]; simp [dot4]
          rw [dot4_sum_sq] at h2
          split_ifs at hsq <;> omega
        simp only [f4SC, a.2, (f4NegIdx a).2, ↓reduceDIte, Fin.eta, hne, ↓reduceIte,
          f4Roots_neg_spec a, show 48 ≤ m.1 by omega]
        rfl
      rw [hcor_eq i, hcor_eq j, hcor_eq l,
          f4SC_root_eq_f4RootN j l (f4NegIdx i) (hbd0 i j l hsum0),
          f4SC_root_eq_f4RootN l i (f4NegIdx j)
            (hbd0 j l i (by rw [← hsum0, add_assoc (f4Roots i), add_comm (f4Roots i)])),
          f4SC_root_eq_f4RootN i j (f4NegIdx l)
            (hbd0 l i j (by rw [← hsum0, add_comm (f4Roots i + f4Roots j), ← add_assoc]))]
      have hl_eq : f4Roots l = -(f4Roots i + f4Roots j) := eq_neg_of_add_eq_zero_right hsum0
      have hl_lk := f4Lookup_eq_some_of_eq (-(f4Roots i + f4Roots j)) l hl_eq
      have hchk := f4SC_jacobi_coroot_check i j c
      simp only [Pi.neg_apply, Pi.add_apply] at hl_lk
      rw [hl_lk] at hchk
      exact hchk
    · have hz : ∀ a b d : Fin 48, f4Roots a + f4Roots b + f4Roots d ≠ 0 →
          f4SC ⟨b.1, by omega⟩ ⟨d.1, by omega⟩ ⟨(f4NegIdx a).1, by omega⟩ = 0 := by
        intro a b d hne
        simp only [f4SC, b.2, d.2, (f4NegIdx a).2, ↓reduceDIte, Fin.eta,
          show ¬ 48 ≤ (f4NegIdx a).1 by omega]
        by_cases hbd : (⟨b.1, by omega⟩ : Fin 52) = ⟨d.1, by omega⟩
        · simp only [hbd, ↓reduceIte]
        · simp only [hbd, ↓reduceIte]
          by_cases hbd0 : f4Roots b + f4Roots d = 0
          · simp only [hbd0, ↓reduceIte]
          · simp only [hbd0, ↓reduceIte]
            by_cases heq : f4Roots b + f4Roots d = f4Roots (f4NegIdx a) ∧
                ¬(b.1 < 24 ∧ d.1 < 24 ∧ 24 ≤ (f4NegIdx a).1)
            · exfalso
              apply hne
              rw [add_assoc, heq.1]
              exact f4Roots_neg_spec a
            · simp only [heq, ↓reduceIte]
      rw [hz i j l hsum0,
          hz j l i (fun h => hsum0 (by rw [← h, add_assoc (f4Roots i), add_comm (f4Roots i)])),
          hz l i j (fun h => hsum0 (by rw [← h, add_comm (f4Roots i + f4Roots j), ← add_assoc]))]
      simp

private lemma f4SC_jacobi (i j l m : Fin 52) :
    (∑ r : Fin 52, f4SC i r m * f4SC j l r) +
    (∑ r : Fin 52, f4SC j r m * f4SC l i r) +
    (∑ r : Fin 52, f4SC l r m * f4SC i j r) = 0 := by
  by_cases hi : i.1 < 48
  · by_cases hj : j.1 < 48
    · by_cases hl : l.1 < 48
      · exact f4SC_jacobi_3roots ⟨i.1, hi⟩ ⟨j.1, hj⟩ ⟨l.1, hl⟩ m
      · have h := f4SC_jacobi_1coroot ⟨l.1 - 48, by omega⟩ ⟨i.1, hi⟩ ⟨j.1, hj⟩ m
        have hl' : (⟨48 + (l.1 - 48), by omega⟩ : Fin 52) = l := Fin.ext (by simp; omega)
        rw [hl'] at h
        rw [← h, add_comm ((∑ r, f4SC i r m * f4SC j l r) + _), add_assoc]
    · by_cases hl : l.1 < 48
      · have h := f4SC_jacobi_1coroot ⟨j.1 - 48, by omega⟩ ⟨l.1, hl⟩ ⟨i.1, hi⟩ m
        have hj' : (⟨48 + (j.1 - 48), by omega⟩ : Fin 52) = j := Fin.ext (by simp; omega)
        rw [hj'] at h
        rw [← h, add_assoc (∑ r, f4SC i r m * f4SC j l r), add_comm (∑ r, f4SC i r m * f4SC j l r)]
      · have hjl0 : ∀ r : Fin 52, f4SC j l r = 0 := fun r => by simp [f4SC, hj, hl]
        have h1 : (∑ r : Fin 52, f4SC i r m * f4SC j l r) = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [hjl0, mul_zero]
        have h2 : (∑ r : Fin 52, f4SC j r m * f4SC l i r) = f4SC j i m * f4SC l i i := by
          rw [Finset.sum_eq_single i]
          · intro r _ hri
            have : f4SC l i r = 0 := by simp [f4SC, hl, hi, hri]
            rw [this, mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        have h3 : (∑ r : Fin 52, f4SC l r m * f4SC i j r) = f4SC l i m * f4SC i j i := by
          rw [Finset.sum_eq_single i]
          · intro r _ hri
            have : f4SC i j r = 0 := by simp [f4SC, hi, hj, hri]
            rw [this, mul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [h1, h2, h3, zero_add]
        by_cases hmi : m = i
        · rw [hmi, f4SC_symm i j i, mul_comm (f4SC l i i)]
          exact zmod2_add_self _
        · have hji : f4SC j i m = 0 := by simp [f4SC, hj, hi, hmi]
          have hli : f4SC l i m = 0 := by simp [f4SC, hl, hi, hmi]
          simp [hji, hli]
  · by_cases hj : j.1 < 48
    · by_cases hl : l.1 < 48
      · have h := f4SC_jacobi_1coroot ⟨i.1 - 48, by omega⟩ ⟨j.1, hj⟩ ⟨l.1, hl⟩ m
        have hi' : (⟨48 + (i.1 - 48), by omega⟩ : Fin 52) = i := Fin.ext (by simp; omega)
        rw [hi'] at h
        exact h
      · have hli0 : ∀ r : Fin 52, f4SC l i r = 0 := fun r => by simp [f4SC, hl, hi]
        have h2 : (∑ r : Fin 52, f4SC j r m * f4SC l i r) = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [hli0, mul_zero]
        have h1 : (∑ r : Fin 52, f4SC i r m * f4SC j l r) = f4SC i j m * f4SC j l j := by
          rw [Finset.sum_eq_single j]
          · intro r _ hrj
            have : f4SC j l r = 0 := by simp [f4SC, hj, hl, hrj]
            rw [this, mul_zero]
          · intro h; exact absurd (Finset.mem_univ j) h
        have h3 : (∑ r : Fin 52, f4SC l r m * f4SC i j r) = f4SC l j m * f4SC i j j := by
          rw [Finset.sum_eq_single j]
          · intro r _ hrj
            have : f4SC i j r = 0 := by simp [f4SC, hi, hj, hrj]
            rw [this, mul_zero]
          · intro h; exact absurd (Finset.mem_univ j) h
        rw [h1, h2, h3, add_zero]
        by_cases hmj : m = j
        · rw [hmj, f4SC_symm j l j, mul_comm (f4SC l j j)]
          exact zmod2_add_self _
        · have hij : f4SC i j m = 0 := by simp [f4SC, hi, hj, hmj]
          have hlj : f4SC l j m = 0 := by simp [f4SC, hl, hj, hmj]
          simp [hij, hlj]
    · by_cases hl : l.1 < 48
      · have hij0 : ∀ r : Fin 52, f4SC i j r = 0 := fun r => by simp [f4SC, hi, hj]
        have h3 : (∑ r : Fin 52, f4SC l r m * f4SC i j r) = 0 :=
          Finset.sum_eq_zero fun r _ => by rw [hij0, mul_zero]
        have h1 : (∑ r : Fin 52, f4SC i r m * f4SC j l r) = f4SC i l m * f4SC j l l := by
          rw [Finset.sum_eq_single l]
          · intro r _ hrl
            have : f4SC j l r = 0 := by simp [f4SC, hj, hl, hrl]
            rw [this, mul_zero]
          · intro h; exact absurd (Finset.mem_univ l) h
        have h2 : (∑ r : Fin 52, f4SC j r m * f4SC l i r) = f4SC j l m * f4SC l i l := by
          rw [Finset.sum_eq_single l]
          · intro r _ hrl
            have : f4SC l i r = 0 := by simp [f4SC, hl, hi, hrl]
            rw [this, mul_zero]
          · intro h; exact absurd (Finset.mem_univ l) h
        rw [h1, h2, h3, add_zero]
        by_cases hml : m = l
        · rw [hml, f4SC_symm l i l, mul_comm (f4SC j l l)]
          exact zmod2_add_self _
        · have hil : f4SC i l m = 0 := by simp [f4SC, hi, hl, hml]
          have hjl : f4SC j l m = 0 := by simp [f4SC, hj, hl, hml]
          simp [hil, hjl]
      · have h1 : ∀ r : Fin 52, f4SC j l r = 0 := fun r => by simp [f4SC, hj, hl]
        have h2 : ∀ r : Fin 52, f4SC l i r = 0 := fun r => by simp [f4SC, hl, hi]
        have h3 : ∀ r : Fin 52, f4SC i j r = 0 := fun r => by simp [f4SC, hi, hj]
        simp [h1, h2, h3]

/-! #### F₄ differential `dσ`, short ideal, simplicity, and centralizer -/

/-- Explicit long-root index `24..47` mapped by `f4PiLongToShort` to short root `0..23`. -/
private def f4LongOfShort (k : Fin 24) : Fin 48 :=
  match k.1 with
  | 0 => 24 | 1 => 27 | 2 => 26 | 3 => 25
  | 4 => 44 | 5 => 47 | 6 => 46 | 7 => 45
  | 8 => 28 | 9 => 37 | 10 => 36 | 11 => 29
  | 12 => 34 | 13 => 43 | 14 => 42 | 15 => 35
  | 16 => 32 | 17 => 41 | 18 => 40 | 19 => 33
  | 20 => 30 | 21 => 39 | 22 => 38 | _ => 31

private def f4ShortOfLong (j : Fin 24) : Fin 24 :=
  match j.1 with
  | 0 => 0 | 1 => 3 | 2 => 2 | 3 => 1
  | 4 => 8 | 5 => 11 | 6 => 20 | 7 => 23
  | 8 => 16 | 9 => 19 | 10 => 12 | 11 => 15
  | 12 => 10 | 13 => 9 | 14 => 22 | 15 => 21
  | 16 => 18 | 17 => 17 | 18 => 14 | 19 => 13
  | 20 => 4 | 21 => 7 | 22 => 6 | _ => 5

private lemma f4Pi_spec : ∀ k : Fin 24,
    24 ≤ (f4LongOfShort k).1 ∧
    (f4PiLongToShort (f4Roots (f4LongOfShort k)) 0,
     f4PiLongToShort (f4Roots (f4LongOfShort k)) 1,
     f4PiLongToShort (f4Roots (f4LongOfShort k)) 2,
     f4PiLongToShort (f4Roots (f4LongOfShort k)) 3) =
    f4Vec ⟨k.1, by omega⟩ := by decide

private lemma f4Pi_unique : ∀ j : Fin 48, 24 ≤ j.1 →
    f4LongOfShort (f4ShortOfLong ⟨j.1 - 24, by omega⟩) = j ∧
    (f4PiLongToShort (f4Roots j) 0,
     f4PiLongToShort (f4Roots j) 1,
     f4PiLongToShort (f4Roots j) 2,
     f4PiLongToShort (f4Roots j) 3) =
    f4Vec ⟨(f4ShortOfLong ⟨j.1 - 24, by omega⟩).1, by omega⟩ := by decide

private def dSigmaF4Src (k : Fin 52) : Option (Fin 52 × ZMod 2) :=
  if hk : k.1 < 24 then some (⟨(f4LongOfShort ⟨k.1, hk⟩).1, by omega⟩, 1)
  else if k.1 = 50 then some (49, 1)
  else if k.1 = 51 then some (48, 1)
  else none

private def dSigmaF4Dst (a : Fin 52) : Option (Fin 52 × ZMod 2) :=
  if ha1 : 24 ≤ a.1 then
    if ha2 : a.1 < 48 then some (⟨(f4ShortOfLong ⟨a.1 - 24, by omega⟩).1, by omega⟩, 1)
    else if a.1 = 48 then some (51, 1)
    else if a.1 = 49 then some (50, 1)
    else none
  else none

private lemma dSigmaF4_eq_src (K : Type*) [CommRing K] [Algebra (ZMod 2) K]
    (x : Fin 52 → K) (k : Fin 52) :
    dSigmaF4 K x k = match dSigmaF4Src k with
      | some (a, s) => x a * algebraMap (ZMod 2) K s
      | none => 0 := by
  simp only [dSigmaF4, dSigmaF4Src]
  split_ifs with hk h50 h51
  · simp only [map_one, mul_one]
    have hsp := f4Pi_spec ⟨k.1, hk⟩
    rw [Finset.sum_eq_single (f4LongOfShort ⟨k.1, hk⟩)]
    · have heq : f4PiLongToShort (f4Roots (f4LongOfShort ⟨k.1, hk⟩)) =
          f4Roots ⟨k.1, by omega⟩ := (f4Roots_eq_iff_vec _ _).mpr hsp.2
      simp [hsp.1, heq]
    · intro j _ hjne
      split_ifs with hc
      · exfalso
        have hu := f4Pi_unique j hc.1
        have heq1 : f4Roots ⟨(f4ShortOfLong ⟨j.1 - 24, by omega⟩).1, by omega⟩ =
            f4Roots ⟨k.1, by omega⟩ := ((f4Roots_eq_iff_vec _ _).mpr hu.2).symm.trans hc.2
        have hki : (⟨(f4ShortOfLong ⟨j.1 - 24, by omega⟩).1, by omega⟩ : Fin 48) = ⟨k.1, by omega⟩ :=
          f4Roots_inj _ _ heq1
        have hki24 : f4ShortOfLong ⟨j.1 - 24, by omega⟩ = ⟨k.1, hk⟩ :=
          Fin.ext (congrArg (fun x : Fin 48 => x.1) hki)
        have hu1 := hu.1
        rw [hki24] at hu1
        exact hjne hu1.symm
      · rfl
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp
  · simp
  · rfl

private lemma dSigmaF4_inv1 : ∀ k a s, dSigmaF4Src k = some (a, s) → dSigmaF4Dst a = some (k, s) := by
  decide

private lemma dSigmaF4_inv2 : ∀ a k s, dSigmaF4Dst a = some (k, s) → dSigmaF4Src k = some (a, s) := by
  decide

/-- Fast check that `dσ` preserves `f4SC` on all 26×26 long-space pairs. -/
private def f4SCFast (i j k : Fin 52) : ZMod 2 :=
  if hi : i.1 < 48 then
    if hj : j.1 < 48 then
      if i = j then 0
      else if f4AddVec ⟨i.1, hi⟩ ⟨j.1, hj⟩ = (0, 0, 0, 0) then
        if hk : 48 ≤ k.1 then f4CorootMod2 (f4Roots ⟨i.1, hi⟩) ⟨k.1 - 48, by omega⟩ else 0
      else if hk : k.1 < 48 then
        if f4AddVec ⟨i.1, hi⟩ ⟨j.1, hj⟩ = f4Vec ⟨k.1, hk⟩ ∧ ¬ (i.1 < 24 ∧ j.1 < 24 ∧ 24 ≤ k.1)
        then 1 else 0
      else 0
    else if k = i then f4CartanFast ⟨i.1, hi⟩ ⟨j.1 - 48, by omega⟩ else 0
  else if hj : j.1 < 48 then
    if k = j then f4CartanFast ⟨j.1, hj⟩ ⟨i.1 - 48, by omega⟩ else 0
  else 0

private lemma f4SC_eq_fast (i j k : Fin 52) : f4SC i j k = f4SCFast i j k := by
  simp only [f4SC, f4SCFast, f4CartanFast]
  by_cases hi : i.1 < 48
  · by_cases hj : j.1 < 48
    · simp only [hi, hj, ↓reduceDIte]
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        have h0 : (f4Roots ⟨i.1, hi⟩ + f4Roots ⟨j.1, hj⟩ = 0) ↔
            f4AddVec ⟨i.1, hi⟩ ⟨j.1, hj⟩ = (0, 0, 0, 0) := f4Roots_eq_iff_vec _ _
        by_cases hs0 : f4AddVec ⟨i.1, hi⟩ ⟨j.1, hj⟩ = (0, 0, 0, 0)
        · simp [h0.mpr hs0, hs0]
        · simp only [hs0, ↓reduceIte, show ¬ (f4Roots ⟨i.1, hi⟩ + f4Roots ⟨j.1, hj⟩ = 0) from
            fun h => hs0 (h0.mp h)]
          by_cases hk : k.1 < 48
          · simp only [hk, ↓reduceDIte]
            have hk_eq : (f4Roots ⟨i.1, hi⟩ + f4Roots ⟨j.1, hj⟩ = f4Roots ⟨k.1, hk⟩) ↔
                f4AddVec ⟨i.1, hi⟩ ⟨j.1, hj⟩ = f4Vec ⟨k.1, hk⟩ := f4Roots_eq_iff_vec _ _
            simp [hk_eq]
          · simp [hk]
    · simp [hi, hj]
  · by_cases hj : j.1 < 48
    · simp [hi, hj]
    · simp [hi, hj]

private lemma f4_long_cartan_short_zero : ∀ k : Fin 24,
    f4CartanFast ⟨24 + k.1, by omega⟩ 2 = 0 ∧ f4CartanFast ⟨24 + k.1, by omega⟩ 3 = 0 := by decide

private lemma f4_short_coroot_long_zero : ∀ j : Fin 24,
    f4CorootMod2 (f4Roots ⟨j.1, by omega⟩) 0 = 0 ∧
    f4CorootMod2 (f4Roots ⟨j.1, by omega⟩) 1 = 0 := by decide

private lemma f4SC_short_ideal (i j k : Fin 52)
    (hj : j.1 < 24 ∨ 50 ≤ j.1) (hk1 : 24 ≤ k.1) (hk2 : k.1 < 50) :
    f4SC i j k = 0 := by
  simp only [f4SC]
  by_cases hi : i.1 < 48
  · by_cases hj48 : j.1 < 48
    · simp only [hi, hj48, ↓reduceDIte]
      by_cases hij : i = j
      · simp [hij]
      · simp only [hij, ↓reduceIte]
        have hj24 : j.1 < 24 := by omega
        by_cases hsum0 : f4Roots ⟨i.1, hi⟩ + f4Roots ⟨j.1, hj48⟩ = 0
        · simp only [hsum0, ↓reduceIte]
          by_cases hk48 : 48 ≤ k.1
          · simp only [hk48, ↓reduceDIte]
            have hneg := f4NegIdx_unique ⟨j.1, hj48⟩ ⟨i.1, hi⟩ (by rw [add_comm]; exact hsum0)
            rw [hneg, ← f4CorootMod2_neg ⟨j.1, hj48⟩]
            have hsc := f4_short_coroot_long_zero ⟨j.1, hj24⟩
            have hc : k.1 - 48 = 0 ∨ k.1 - 48 = 1 := by omega
            rcases hc with hc | hc
            · have heq : (⟨k.1 - 48, by omega⟩ : Fin 4) = 0 := Fin.ext hc
              rw [heq]; exact hsc.1
            · have heq : (⟨k.1 - 48, by omega⟩ : Fin 4) = 1 := Fin.ext hc
              rw [heq]; exact hsc.2
          · simp [hk48]
        · simp only [hsum0, ↓reduceIte]
          by_cases hk48 : k.1 < 48
          · simp only [hk48, ↓reduceDIte]
            by_cases hi24 : i.1 < 24
            · simp [hi24, hj24, hk1]
            · -- long root i + short root j cannot equal long root k (norm^2 = 8+4+2*dot ≡ 4 mod 8)
              have hne : f4Roots ⟨i.1, hi⟩ + f4Roots ⟨j.1, hj48⟩ ≠ f4Roots ⟨k.1, hk48⟩ := by
                intro heq
                have hni := f4Roots_norm_sq ⟨i.1, hi⟩
                have hnj := f4Roots_norm_sq ⟨j.1, hj48⟩
                have hnk := f4Roots_norm_sq ⟨k.1, hk48⟩
                simp only [hi24, hj24, show ¬ k.1 < 24 by omega, ↓reduceIte] at hni hnj hnk
                have hvec0 : f4AddVec ⟨i.1, hi⟩ ⟨j.1, hj48⟩ ≠ (0, 0, 0, 0) := fun h =>
                  hsum0 ((f4Roots_eq_iff_vec _ _).mpr h)
                have hdot := f4Roots_dot_range ⟨i.1, hi⟩ ⟨j.1, hj48⟩
                  (fun h => hij (Fin.ext (congrArg (fun x : Fin 48 => x.1) h))) hvec0
                simp only [hi24, false_and, ↓reduceIte] at hdot
                have hsq : dot4 (f4Roots ⟨i.1, hi⟩ + f4Roots ⟨j.1, hj48⟩)
                    (f4Roots ⟨i.1, hi⟩ + f4Roots ⟨j.1, hj48⟩) = 8 := by rw [heq, hnk]
                rw [dot4_sum_sq, hni, hnj] at hsq
                rcases hdot with h | h | h <;> omega
              simp [hne]
          · simp [hk48]
    · simp only [hi, hj48, ↓reduceDIte]
      by_cases hki : k = i
      · subst hki
        have hlc := f4_long_cartan_short_zero ⟨k.1 - 24, by omega⟩
        have hkeq : (⟨24 + (k.1 - 24), by omega⟩ : Fin 48) = ⟨k.1, hi⟩ := Fin.ext (by simp; omega)
        have hjc : j.1 - 48 = 2 ∨ j.1 - 48 = 3 := by omega
        simp only [↓reduceIte]
        rcases hjc with hjc | hjc
        · have heq : (⟨j.1 - 48, by omega⟩ : Fin 4) = 2 := Fin.ext hjc
          rw [heq]; simpa [f4CartanFast, hkeq] using hlc.1
        · have heq : (⟨j.1 - 48, by omega⟩ : Fin 4) = 3 := Fin.ext hjc
          rw [heq]; simpa [f4CartanFast, hkeq] using hlc.2
      · simp [hki]
  · by_cases hj48 : j.1 < 48
    · simp only [hi, hj48, ↓reduceDIte]
      have hkj : k ≠ j := fun h => by subst h; omega
      simp [hkj]
    · simp [hi, hj48]

private lemma f4Pi_add_eq : ∀ a b : Fin 24,
    (f4AddVec (f4LongOfShort a) (f4LongOfShort b) = (0, 0, 0, 0) ↔
     f4AddVec ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = (0, 0, 0, 0)) ∧
    (f4AddVec (f4LongOfShort a) (f4LongOfShort b) = (0, 0, 0, 0) →
      f4CorootMod2 (f4Roots (f4LongOfShort a)) 0 = f4CorootMod2 (f4Roots ⟨a.1, by omega⟩) 3 ∧
      f4CorootMod2 (f4Roots (f4LongOfShort a)) 1 = f4CorootMod2 (f4Roots ⟨a.1, by omega⟩) 2) ∧
    ((match f4Lookup (f4AddVec (f4LongOfShort a) (f4LongOfShort b)),
            f4Lookup (f4AddVec ⟨a.1, by omega⟩ ⟨b.1, by omega⟩) with
      | some r, some m => decide (24 ≤ r.1 ∧ m.1 < 24 ∧ f4LongOfShort ⟨m.1 % 24, Nat.mod_lt _ (by omega)⟩ = r)
      | none, some m => decide (24 ≤ m.1)
      | none, none => true
      | some _, none => false) = true) := by decide

private lemma f4Pi_cartan_eq : ∀ a : Fin 24,
    f4CartanFast (f4LongOfShort a) 0 = f4CartanFast ⟨a.1, by omega⟩ 3 ∧
    f4CartanFast (f4LongOfShort a) 1 = f4CartanFast ⟨a.1, by omega⟩ 2 := by decide

private lemma dSigmaF4_endo_sc (i j m : Fin 52) :
    (match dSigmaF4Src m with | some (r, s) => f4SC i j r * s | none => 0) =
    match dSigmaF4Dst i, dSigmaF4Dst j with
    | some (a, sa), some (b, sb) => sa * sb * f4SC a b m
    | _, _ => 0 := by
  have hdst_short : ∀ x y s, dSigmaF4Dst x = some (y, s) →
      (y.1 < 24 ∨ 50 ≤ y.1) ∧ s = 1 := by decide
  have hsrc_long : ∀ x y s, dSigmaF4Src x = some (y, s) →
      (24 ≤ y.1 ∧ y.1 < 50) ∧ s = 1 := by decide
  cases hm : dSigmaF4Src m with
  | none =>
    have hm_long : 24 ≤ m.1 ∧ m.1 < 50 := by
      have : ∀ x : Fin 52, dSigmaF4Src x = none → 24 ≤ x.1 ∧ x.1 < 50 := by decide
      exact this m hm
    cases hi : dSigmaF4Dst i with
    | none => rfl
    | some pi =>
      cases hj : dSigmaF4Dst j with
      | none => rfl
      | some pj =>
        rcases pi with ⟨a, sa⟩; rcases pj with ⟨b, sb⟩
        have hb := (hdst_short j b sb hj).1
        dsimp only
        rw [f4SC_short_ideal a b m hb hm_long.1 hm_long.2, mul_zero]
  | some pm =>
    rcases pm with ⟨r, sr⟩
    have hr := hsrc_long m r sr hm
    dsimp only
    rw [hr.2, mul_one]
    rw [hr.2] at hm
    cases hi : dSigmaF4Dst i with
    | none =>
      have hi_short : i.1 < 24 ∨ 50 ≤ i.1 := by
        have : ∀ x : Fin 52, dSigmaF4Dst x = none → x.1 < 24 ∨ 50 ≤ x.1 := by decide
        exact this i hi
      rw [f4SC_symm, f4SC_short_ideal j i r hi_short hr.1.1 hr.1.2]
    | some pi =>
      cases hj : dSigmaF4Dst j with
      | none =>
        have hj_short : j.1 < 24 ∨ 50 ≤ j.1 := by
          have : ∀ x : Fin 52, dSigmaF4Dst x = none → x.1 < 24 ∨ 50 ≤ x.1 := by decide
          exact this j hj
        exact f4SC_short_ideal i j r hj_short hr.1.1 hr.1.2
      | some pj =>
        rcases pi with ⟨a, sa⟩; rcases pj with ⟨b, sb⟩
        have ha := hdst_short i a sa hi
        have hb := hdst_short j b sb hj
        dsimp only
        rw [ha.2, hb.2, one_mul, one_mul]
        have hi_src := dSigmaF4_inv2 i a sa hi
        have hj_src := dSigmaF4_inv2 j b sb hj
        rw [ha.2] at hi_src; rw [hb.2] at hj_src
        -- Now i = src a, j = src b, r = src m
        by_cases ha24 : a.1 < 24
        · have hi_eq : i = ⟨(f4LongOfShort ⟨a.1, ha24⟩).1, by omega⟩ := by
            simp only [dSigmaF4Src, ha24, ↓reduceDIte] at hi_src
            exact (congrArg Prod.fst (Option.some.inj hi_src)).symm
          by_cases hb24 : b.1 < 24
          · have hj_eq : j = ⟨(f4LongOfShort ⟨b.1, hb24⟩).1, by omega⟩ := by
              simp only [dSigmaF4Src, hb24, ↓reduceDIte] at hj_src
              exact (congrArg Prod.fst (Option.some.inj hj_src)).symm
            -- Both i and j are long roots; a and b are short roots
            subst hi_eq; subst hj_eq
            have hpi := f4Pi_add_eq ⟨a.1, ha24⟩ ⟨b.1, hb24⟩
            rw [f4SC_eq_fast, f4SC_eq_fast]
            simp only [f4SCFast, (f4LongOfShort ⟨a.1, ha24⟩).2, (f4LongOfShort ⟨b.1, hb24⟩).2,
              show a.1 < 48 by omega, show b.1 < 48 by omega, ↓reduceDIte]
            by_cases hab : a = b
            · subst hab; simp
            · have hab_long : (⟨(f4LongOfShort ⟨a.1, ha24⟩).1, by omega⟩ : Fin 52) ≠
                  ⟨(f4LongOfShort ⟨b.1, hb24⟩).1, by omega⟩ := by
                intro h
                have h1 : f4LongOfShort ⟨a.1, ha24⟩ = f4LongOfShort ⟨b.1, hb24⟩ :=
                  Fin.ext (congrArg (fun x : Fin 52 => x.1) h)
                have h2 := f4Pi_spec ⟨a.1, ha24⟩
                have h3 := f4Pi_spec ⟨b.1, hb24⟩
                rw [h1] at h2
                have h4 : f4Roots ⟨a.1, by omega⟩ = f4Roots ⟨b.1, by omega⟩ :=
                  (f4Roots_eq_iff_vec _ _).mpr (h2.2.symm.trans h3.2)
                exact hab (Fin.ext (congrArg (fun x : Fin 48 => x.1) (f4Roots_inj _ _ h4)))
              simp only [hab, hab_long, ↓reduceIte]
              by_cases hs0 : f4AddVec ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = (0, 0, 0, 0)
              · have hs0L := hpi.1.mpr hs0
                simp only [hs0, hs0L, ↓reduceIte]
                by_cases hm24 : m.1 < 24
                · have hr_lt : r.1 < 48 := by
                    simp only [dSigmaF4Src, hm24, ↓reduceDIte] at hm
                    have hr_eq : r = ⟨(f4LongOfShort ⟨m.1, hm24⟩).1, by omega⟩ :=
                      (congrArg Prod.fst (Option.some.inj hm)).symm
                    rw [hr_eq]; exact (f4LongOfShort ⟨m.1, hm24⟩).2
                  simp [show ¬ 48 ≤ r.1 by omega, show ¬ 48 ≤ m.1 by omega]
                · have hcor := hpi.2.1 hs0L
                  have hm50 : m.1 = 50 ∨ m.1 = 51 := by
                    by_cases h50 : m.1 = 50
                    · exact Or.inl h50
                    · by_cases h51 : m.1 = 51
                      · exact Or.inr h51
                      · simp [dSigmaF4Src, hm24, h50, h51] at hm
                  rcases hm50 with h50 | h51
                  · simp only [dSigmaF4Src, h50, ↓reduceIte] at hm
                    have hr49 : r = 49 := (congrArg Prod.fst (Option.some.inj hm)).symm
                    subst hr49
                    simp only [show 48 ≤ (49 : Fin 52).1 by omega, show 48 ≤ m.1 by omega, ↓reduceDIte]
                    have heq1 : (⟨(49 : Fin 52).1 - 48, by omega⟩ : Fin 4) = 1 := Fin.ext rfl
                    have heq2 : (⟨m.1 - 48, by omega⟩ : Fin 4) = 2 := Fin.ext (by change m.1 - 48 = 2; omega)
                    rw [heq1, heq2]; exact hcor.2
                  · simp only [dSigmaF4Src, h51, ↓reduceIte] at hm
                    have hr48 : r = 48 := (congrArg Prod.fst (Option.some.inj hm)).symm
                    subst hr48
                    simp only [show 48 ≤ (48 : Fin 52).1 by omega, show 48 ≤ m.1 by omega, ↓reduceDIte]
                    have heq1 : (⟨(48 : Fin 52).1 - 48, by omega⟩ : Fin 4) = 0 := Fin.ext rfl
                    have heq2 : (⟨m.1 - 48, by omega⟩ : Fin 4) = 3 := Fin.ext (by change m.1 - 48 = 3; omega)
                    rw [heq1, heq2]; exact hcor.1
              · have hs0L : f4AddVec (f4LongOfShort ⟨a.1, ha24⟩) (f4LongOfShort ⟨b.1, hb24⟩) ≠ (0, 0, 0, 0) :=
                  fun h => hs0 (hpi.1.mp h)
                simp only [hs0, hs0L, ↓reduceIte]
                by_cases hm24 : m.1 < 24
                · simp only [dSigmaF4Src, hm24, ↓reduceDIte] at hm
                  have hr_eq : r = ⟨(f4LongOfShort ⟨m.1, hm24⟩).1, by omega⟩ :=
                    (congrArg Prod.fst (Option.some.inj hm)).symm
                  rw [hr_eq]
                  simp only [(f4LongOfShort ⟨m.1, hm24⟩).2, show m.1 < 48 by omega, ↓reduceDIte,
                    show ¬ 24 ≤ m.1 by omega, show ¬ (f4LongOfShort ⟨a.1, ha24⟩).1 < 24 from
                      Nat.not_lt.mpr (f4Pi_spec ⟨a.1, ha24⟩).1, false_and, not_false_eq_true, and_true]
                  have h3 := hpi.2.2
                  have hs1 := f4Lookup_add_sound (f4LongOfShort ⟨a.1, ha24⟩) (f4LongOfShort ⟨b.1, hb24⟩)
                  have hs2 := f4Lookup_add_sound ⟨a.1, by omega⟩ ⟨b.1, by omega⟩
                  cases hl1 : f4Lookup (f4AddVec (f4LongOfShort ⟨a.1, ha24⟩) (f4LongOfShort ⟨b.1, hb24⟩)) with
                  | none =>
                    rw [hl1] at h3 hs1
                    have hneL : f4AddVec (f4LongOfShort ⟨a.1, ha24⟩) (f4LongOfShort ⟨b.1, hb24⟩) ≠
                        f4Vec (f4LongOfShort ⟨m.1, hm24⟩) := by
                      intro heq
                      have := f4Lookup_vec (f4LongOfShort ⟨m.1, hm24⟩)
                      rw [← heq, hl1] at this; cases this
                    have hneS : f4AddVec ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ ≠ f4Vec ⟨m.1, by omega⟩ := by
                      intro heq
                      have := f4Lookup_vec ⟨m.1, by omega⟩
                      rw [← heq] at this
                      rw [this] at h3
                      have h3' : 24 ≤ m.1 := of_decide_eq_true h3
                      omega
                    simp [hneL, hneS]
                  | some r0 =>
                    rw [hl1] at h3 hs1
                    cases hl2 : f4Lookup (f4AddVec ⟨a.1, by omega⟩ ⟨b.1, by omega⟩) with
                    | none => rw [hl2] at h3; cases h3
                    | some m0 =>
                      rw [hl2] at h3 hs2
                      have h3 := of_decide_eq_true h3
                      have heqL : (f4AddVec (f4LongOfShort ⟨a.1, ha24⟩) (f4LongOfShort ⟨b.1, hb24⟩) =
                          f4Vec (f4LongOfShort ⟨m.1, hm24⟩)) ↔ r0 = f4LongOfShort ⟨m.1, hm24⟩ := by
                        rw [← hs1]; constructor
                        · intro h; exact f4Roots_inj _ _ ((f4Roots_eq_iff_vec _ _).mpr h)
                        · intro h; rw [h]
                      have heqS : (f4AddVec ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ = f4Vec ⟨m.1, by omega⟩) ↔
                          m0 = ⟨m.1, by omega⟩ := by
                        rw [← hs2]; constructor
                        · intro h; exact f4Roots_inj _ _ ((f4Roots_eq_iff_vec _ _).mpr h)
                        · intro h; rw [h]
                      simp only [Fin.eta, heqL, heqS, and_false, not_false_eq_true, and_true]
                      have hiff : (r0 = f4LongOfShort ⟨m.1, hm24⟩) ↔ (m0 = ⟨m.1, by omega⟩) := by
                        have hm0_mod : (⟨m0.1 % 24, Nat.mod_lt _ (by omega)⟩ : Fin 24) = ⟨m0.1, h3.2.1⟩ :=
                          Fin.ext (Nat.mod_eq_of_lt h3.2.1)
                        have hr0_eq : f4LongOfShort ⟨m0.1, h3.2.1⟩ = r0 := by
                          rw [← hm0_mod]; exact h3.2.2
                        rw [← hr0_eq]
                        constructor
                        · intro h
                          have hsp1 := f4Pi_spec ⟨m0.1, h3.2.1⟩
                          have hsp2 := f4Pi_spec ⟨m.1, hm24⟩
                          rw [h] at hsp1
                          have := f4Roots_inj _ _ ((f4Roots_eq_iff_vec _ _).mpr (hsp1.2.symm.trans hsp2.2))
                          exact this
                        · intro h
                          have : (⟨m0.1, h3.2.1⟩ : Fin 24) = ⟨m.1, hm24⟩ := Fin.ext (congrArg (fun x : Fin 48 => x.1) h)
                          rw [this]
                      simp [hiff]
                · -- m ∈ {50, 51}, r ∈ {48, 49}, neither is < 48
                  have hm50 : m.1 = 50 ∨ m.1 = 51 := by
                    by_cases h50 : m.1 = 50
                    · exact Or.inl h50
                    · by_cases h51 : m.1 = 51
                      · exact Or.inr h51
                      · simp [dSigmaF4Src, hm24, h50, h51] at hm
                  have hr48 : ¬ r.1 < 48 := by
                    rcases hm50 with h50 | h51
                    · simp only [dSigmaF4Src, h50, ↓reduceIte] at hm
                      have hr49 : r = 49 := (congrArg Prod.fst (Option.some.inj hm)).symm
                      rw [hr49]; omega
                    · simp only [dSigmaF4Src, h51, ↓reduceIte] at hm
                      have hr48' : r = 48 := (congrArg Prod.fst (Option.some.inj hm)).symm
                      rw [hr48']; omega
                  simp [hr48, show ¬ m.1 < 48 by omega]
          · -- a is short root, b ∈ {50, 51} (so i is long root, j ∈ {48, 49})
            have hb50 : b.1 = 50 ∨ b.1 = 51 := by omega
            have hc := f4Pi_cartan_eq ⟨a.1, ha24⟩
            subst hi_eq
            rw [f4SC_eq_fast, f4SC_eq_fast]
            rcases hb50 with hb50 | hb51
            · simp only [dSigmaF4Src, hb50, ↓reduceIte] at hj_src
              have hj49 : j = 49 := (congrArg Prod.fst (Option.some.inj hj_src)).symm
              subst hj49
              simp only [f4SCFast, (f4LongOfShort ⟨a.1, ha24⟩).2, show a.1 < 48 by omega,
                show ¬ (49 : Fin 52).1 < 48 by omega, show ¬ b.1 < 48 by omega, ↓reduceDIte]
              have hrm : (r = ⟨(f4LongOfShort ⟨a.1, ha24⟩).1, by omega⟩) ↔ m = a := by
                constructor
                · intro h
                  rw [h] at hm
                  have hd := dSigmaF4_inv1 m _ 1 hm
                  have hda := dSigmaF4_inv1 a _ 1 hi_src
                  rw [hd] at hda
                  exact congrArg Prod.fst (Option.some.inj hda)
                · intro h; subst h; rw [hi_src] at hm
                  exact (congrArg Prod.fst (Option.some.inj hm)).symm
              by_cases hma : m = a
              · subst hma
                simp only [hrm.mpr rfl, ↓reduceIte]
                have h1 : (⟨(49 : Fin 52).1 - 48, by omega⟩ : Fin 4) = 1 := Fin.ext rfl
                have h2 : (⟨b.1 - 48, by omega⟩ : Fin 4) = 2 := Fin.ext (by change b.1 - 48 = 2; omega)
                rw [h1, h2]; exact hc.2
              · simp [hma, show r ≠ ⟨(f4LongOfShort ⟨a.1, ha24⟩).1, by omega⟩ from fun h => hma (hrm.mp h)]
            · simp only [dSigmaF4Src, hb51, ↓reduceIte] at hj_src
              have hj48 : j = 48 := (congrArg Prod.fst (Option.some.inj hj_src)).symm
              subst hj48
              simp only [f4SCFast, (f4LongOfShort ⟨a.1, ha24⟩).2, show a.1 < 48 by omega,
                show ¬ (48 : Fin 52).1 < 48 by omega, show ¬ b.1 < 48 by omega, ↓reduceDIte]
              have hrm : (r = ⟨(f4LongOfShort ⟨a.1, ha24⟩).1, by omega⟩) ↔ m = a := by
                constructor
                · intro h
                  rw [h] at hm
                  have hd := dSigmaF4_inv1 m _ 1 hm
                  have hda := dSigmaF4_inv1 a _ 1 hi_src
                  rw [hd] at hda
                  exact congrArg Prod.fst (Option.some.inj hda)
                · intro h; subst h; rw [hi_src] at hm
                  exact (congrArg Prod.fst (Option.some.inj hm)).symm
              by_cases hma : m = a
              · subst hma
                simp only [hrm.mpr rfl, ↓reduceIte]
                have h1 : (⟨(48 : Fin 52).1 - 48, by omega⟩ : Fin 4) = 0 := Fin.ext rfl
                have h2 : (⟨b.1 - 48, by omega⟩ : Fin 4) = 3 := Fin.ext (by change b.1 - 48 = 3; omega)
                rw [h1, h2]; exact hc.1
              · simp [hma, show r ≠ ⟨(f4LongOfShort ⟨a.1, ha24⟩).1, by omega⟩ from fun h => hma (hrm.mp h)]
        · -- a ∈ {50, 51} (so i ∈ {48, 49})
          by_cases hb24 : b.1 < 24
          · -- symmetric to above: swap i, j via f4SC_symm
            rw [f4SC_symm i j r, f4SC_symm a b m]
            have ha50 : a.1 = 50 ∨ a.1 = 51 := by omega
            have hc := f4Pi_cartan_eq ⟨b.1, hb24⟩
            have hj_eq : j = ⟨(f4LongOfShort ⟨b.1, hb24⟩).1, by omega⟩ := by
              simp only [dSigmaF4Src, hb24, ↓reduceDIte] at hj_src
              exact (congrArg Prod.fst (Option.some.inj hj_src)).symm
            subst hj_eq
            rw [f4SC_eq_fast, f4SC_eq_fast]
            rcases ha50 with ha50 | ha51
            · simp only [dSigmaF4Src, ha50, ↓reduceIte] at hi_src
              have hi49 : i = 49 := (congrArg Prod.fst (Option.some.inj hi_src)).symm
              subst hi49
              simp only [f4SCFast, (f4LongOfShort ⟨b.1, hb24⟩).2, show b.1 < 48 by omega,
                show ¬ (49 : Fin 52).1 < 48 by omega, show ¬ a.1 < 48 by omega, ↓reduceDIte]
              have hrm : (r = ⟨(f4LongOfShort ⟨b.1, hb24⟩).1, by omega⟩) ↔ m = b := by
                constructor
                · intro h
                  rw [h] at hm
                  have hd := dSigmaF4_inv1 m _ 1 hm
                  have hdb := dSigmaF4_inv1 b _ 1 hj_src
                  rw [hd] at hdb
                  exact congrArg Prod.fst (Option.some.inj hdb)
                · intro h; subst h; rw [hj_src] at hm
                  exact (congrArg Prod.fst (Option.some.inj hm)).symm
              by_cases hmb : m = b
              · subst hmb
                simp only [hrm.mpr rfl, ↓reduceIte]
                have h1 : (⟨(49 : Fin 52).1 - 48, by omega⟩ : Fin 4) = 1 := Fin.ext rfl
                have h2 : (⟨a.1 - 48, by omega⟩ : Fin 4) = 2 := Fin.ext (by change a.1 - 48 = 2; omega)
                rw [h1, h2]; exact hc.2
              · simp [hmb, show r ≠ ⟨(f4LongOfShort ⟨b.1, hb24⟩).1, by omega⟩ from fun h => hmb (hrm.mp h)]
            · simp only [dSigmaF4Src, ha51, ↓reduceIte] at hi_src
              have hi48 : i = 48 := (congrArg Prod.fst (Option.some.inj hi_src)).symm
              subst hi48
              simp only [f4SCFast, (f4LongOfShort ⟨b.1, hb24⟩).2, show b.1 < 48 by omega,
                show ¬ (48 : Fin 52).1 < 48 by omega, show ¬ a.1 < 48 by omega, ↓reduceDIte]
              have hrm : (r = ⟨(f4LongOfShort ⟨b.1, hb24⟩).1, by omega⟩) ↔ m = b := by
                constructor
                · intro h
                  rw [h] at hm
                  have hd := dSigmaF4_inv1 m _ 1 hm
                  have hdb := dSigmaF4_inv1 b _ 1 hj_src
                  rw [hd] at hdb
                  exact congrArg Prod.fst (Option.some.inj hdb)
                · intro h; subst h; rw [hj_src] at hm
                  exact (congrArg Prod.fst (Option.some.inj hm)).symm
              by_cases hmb : m = b
              · subst hmb
                simp only [hrm.mpr rfl, ↓reduceIte]
                have h1 : (⟨(48 : Fin 52).1 - 48, by omega⟩ : Fin 4) = 0 := Fin.ext rfl
                have h2 : (⟨a.1 - 48, by omega⟩ : Fin 4) = 3 := Fin.ext (by change a.1 - 48 = 3; omega)
                rw [h1, h2]; exact hc.1
              · simp [hmb, show r ≠ ⟨(f4LongOfShort ⟨b.1, hb24⟩).1, by omega⟩ from fun h => hmb (hrm.mp h)]
          · -- Both a, b ∈ {50, 51}, both i, j ∈ {48, 49}: both brackets are 0
            have hi48 : ¬ i.1 < 48 := by
              have : ∀ x y, dSigmaF4Src x = some (y, 1) → 50 ≤ x.1 → 48 ≤ y.1 := by decide
              have := this a i hi_src (by omega); omega
            have hj48 : ¬ j.1 < 48 := by
              have : ∀ x y, dSigmaF4Src x = some (y, 1) → 50 ≤ x.1 → 48 ≤ y.1 := by decide
              have := this b j hj_src (by omega); omega
            simp [f4SC, hi48, hj48, show ¬ a.1 < 48 by omega, show ¬ b.1 < 48 by omega]

private lemma dSigmaF4_isLieEndo (K : Type*) [CommRing K] [Algebra (ZMod 2) K] :
    IsLieEndo K (bracketF4 K) (dSigmaF4 K) :=
  isLieEndo_of_partialBijection 2 52 f4SC K (dSigmaF4 K) dSigmaF4Src dSigmaF4Dst
    (by intro x k; rw [dSigmaF4_eq_src K x k]; cases dSigmaF4Src k <;> rfl) dSigmaF4_inv1 dSigmaF4_inv2
    (by intro i j m; have h := dSigmaF4_endo_sc i j m; cases hm : dSigmaF4Src m <;> cases hi : dSigmaF4Dst i <;> cases hj : dSigmaF4Dst j <;> simp only [hm, hi, hj] at h <;> first | rfl | exact h)

private lemma dSigmaF4_sq_src : ∀ (k a : Fin 52) (s : ZMod 2),
    dSigmaF4Src k = some (a, s) → dSigmaF4Src a = none := by decide

private lemma dSigmaF4_src_range : ∀ (m a : Fin 52) (s : ZMod 2),
    dSigmaF4Src m = some (a, s) → 24 ≤ a.1 ∧ a.1 < 50 := by decide

private lemma dSigmaF4_src_one : ∀ (m b : Fin 52) (t : ZMod 2),
    dSigmaF4Src m = some (b, t) → t = 1 := by decide

private lemma dSigmaF4_sq (K : Type*) [CommRing K] [Algebra (ZMod 2) K] (x : Fin 52 → K) :
    dSigmaF4 K (dSigmaF4 K x) = 0 := by
  funext k
  rw [dSigmaF4_eq_src K (dSigmaF4 K x) k]
  cases hs : dSigmaF4Src k with
  | none => rfl
  | some p =>
    rcases p with ⟨a, s⟩
    dsimp only
    rw [dSigmaF4_eq_src K x a, dSigmaF4_sq_src k a s hs, zero_mul]; rfl

private lemma dSigmaF4_ker (K : Type*) [CommRing K] [Algebra (ZMod 2) K] :
    {x | dSigmaF4 K x = 0} = shortIdealF4 K := by
  ext x
  change dSigmaF4 K x = 0 ↔ ∀ i : Fin 52, 24 ≤ i.1 → i.1 < 50 → x i = 0
  constructor
  · intro hx i hi1 hi2
    have hd : ∃ k : Fin 52, dSigmaF4Src k = some (i, 1) := by
      have hne : ∀ a : Fin 52, 24 ≤ a.1 → a.1 < 50 → dSigmaF4Dst a ≠ none := by decide
      cases hd_i : dSigmaF4Dst i with
      | none => exact absurd hd_i (hne i hi1 hi2)
      | some p =>
        rcases p with ⟨k, s⟩
        have hs := dSigmaF4_inv2 i k s hd_i
        have hs1 := dSigmaF4_src_one k i s hs
        rw [hs1] at hs
        exact ⟨k, hs⟩
    rcases hd with ⟨k, hk⟩
    have hkx := congrFun hx k
    rw [dSigmaF4_eq_src K x k, hk] at hkx
    dsimp only at hkx
    rw [map_one, mul_one] at hkx
    exact hkx
  · intro hx
    funext k
    rw [dSigmaF4_eq_src K x k]
    cases hs : dSigmaF4Src k with
    | none => rfl
    | some p =>
      rcases p with ⟨a, s⟩
      dsimp only
      have hr := dSigmaF4_src_range k a s hs
      rw [hx a hr.1 hr.2, zero_mul]; rfl

private lemma dSigmaF4_range (K : Type*) [CommRing K] [Algebra (ZMod 2) K] :
    Set.range (dSigmaF4 K) = shortIdealF4 K := by
  ext y
  change (∃ x, dSigmaF4 K x = y) ↔ ∀ i : Fin 52, 24 ≤ i.1 → i.1 < 50 → y i = 0
  constructor
  · rintro ⟨x, rfl⟩ i hi1 hi2
    rw [dSigmaF4_eq_src K x i]
    have hnone : ∀ a : Fin 52, 24 ≤ a.1 → a.1 < 50 → dSigmaF4Src a = none := by decide
    rw [hnone i hi1 hi2]
  · intro hy
    refine ⟨fun a => match dSigmaF4Dst a with | some (k, _) => y k | none => 0, ?_⟩
    funext k
    rw [dSigmaF4_eq_src K _ k]
    cases hs : dSigmaF4Src k with
    | none =>
      have hlong : ∀ m : Fin 52, dSigmaF4Src m = none → 24 ≤ m.1 ∧ m.1 < 50 := by decide
      have hm := hlong k hs
      exact (hy k hm.1 hm.2).symm
    | some p =>
      rcases p with ⟨a, s⟩
      dsimp only
      have hd := dSigmaF4_inv1 k a s hs
      rw [hd, dSigmaF4_src_one k a s hs, map_one, mul_one]

private lemma dSigmaF4_comm_aut (K : Type*) [CommRing K] [Algebra (ZMod 2) K]
    (θ : K ≃+* K) (x : Fin 52 → K) :
    dSigmaF4 K (fun i => θ (x i)) = fun i => θ (dSigmaF4 K x i) := by
  funext k
  rw [dSigmaF4_eq_src K (fun i => θ (x i)) k, dSigmaF4_eq_src K x k]
  cases hs : dSigmaF4Src k with
  | none => exact (map_zero θ).symm
  | some p =>
    rcases p with ⟨a, s⟩
    dsimp only
    rw [dSigmaF4_src_one k a s hs, map_one, mul_one, mul_one]

private lemma shortIdealF4_isLieIdeal (K : Type*) [CommRing K] [Algebra (ZMod 2) K] :
    IsLieIdeal K (bracketF4 K) (shortIdealF4 K) := by
  refine ⟨Set.subset_univ _, fun _ _ _ => rfl, ?_, ?_, ?_⟩
  · intro x hx y hy i hi1 hi2
    simp [hx i hi1 hi2, hy i hi1 hi2]
  · intro c x hx i hi1 hi2
    simp [hx i hi1 hi2]
  · intro x _ y hy k hk1 hk2
    simp only [bracketF4, chevalleyBracket]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j.1 < 24 ∨ 50 ≤ j.1
    · rw [f4SC_short_ideal i j k hj hk1 hk2, map_zero, mul_zero]
    · have hyj : y j = 0 := hy j (by omega) (by omega)
      simp [hyj]

private lemma basis_mem_shortIdealF4 (K : Type*) [CommRing K] (i : Fin 52)
    (hi : i.1 < 24 ∨ 50 ≤ i.1) : basis K i ∈ shortIdealF4 K := by
  intro k hk1 hk2
  have hne : k ≠ i := fun h => by subst h; omega
  exact basis_apply_ne K hne

private lemma f4_br_coroot_eq (K : Type*) [CommRing K] [Algebra (ZMod 2) K]
    (h : Fin 52) (hh : 48 ≤ h.1) (x : Fin 52 → K) (k : Fin 52) :
    bracketF4 K (basis K h) x k = x k * algebraMap (ZMod 2) K (f4SC h k k) := by
  rw [bracketF4, chevalleyBracket_basis_left]
  rw [Finset.sum_eq_single k]
  · intro j _ hjk
    have h0 : f4SC h j k = 0 := by
      simp only [f4SC, show ¬ h.1 < 48 by omega, ↓reduceDIte]
      split_ifs with hj hkj
      · exact absurd hkj.symm hjk
      · rfl
      · rfl
    rw [h0, map_zero, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- 2-bracket zero-isolators `(s, t, u)` for each of the 24 short roots of `F₄`. -/
private def f4Iso (r : Fin 24) : Fin 24 × Fin 24 × Fin 24 :=
  match r.1 with
  | 0 => (8, 1, 8) | 1 => (8, 0, 8) | 2 => (8, 3, 8) | 3 => (8, 2, 8)
  | 4 => (8, 5, 8) | 5 => (8, 4, 8) | 6 => (8, 7, 8) | 7 => (8, 6, 8)
  | 8 => (23, 1, 1) | 9 => (22, 0, 0) | 10 => (21, 1, 1) | 11 => (20, 0, 0)
  | 12 => (19, 1, 1) | 13 => (18, 0, 0) | 14 => (17, 1, 1) | 15 => (16, 0, 0)
  | 16 => (15, 1, 1) | 17 => (14, 0, 0) | 18 => (13, 1, 1) | 19 => (12, 0, 0)
  | 20 => (11, 1, 1) | 21 => (10, 0, 0) | 22 => (9, 1, 1) | _ => (8, 0, 0)

private def f4Weight (r : Fin 24) : ZMod 2 × ZMod 2 :=
  (f4SCFast 50 ⟨r.1, by omega⟩ ⟨r.1, by omega⟩, f4SCFast 51 ⟨r.1, by omega⟩ ⟨r.1, by omega⟩)

/-- O(1) list of nonzero output indices of `[e_t, e_{r'}]` for short roots `t, r' < 24`. -/
private def f4ShortOut (t r' : Fin 24) : List (Fin 52) :=
  if t = r' then []
  else if f4AddVec ⟨t.1, by omega⟩ ⟨r'.1, by omega⟩ = (0, 0, 0, 0) then
    (if f4CorootMod2 (f4Roots ⟨t.1, by omega⟩) 2 = 1 then [50] else []) ++
    (if f4CorootMod2 (f4Roots ⟨t.1, by omega⟩) 3 = 1 then [51] else [])
  else match f4Lookup (f4AddVec ⟨t.1, by omega⟩ ⟨r'.1, by omega⟩) with
    | some k => if k.1 < 24 then [⟨k.1, by omega⟩] else []
    | none => []

private lemma f4ShortOut_nodup : ∀ a b : Fin 24, (f4ShortOut a b).Nodup := by decide

private lemma f4ShortOut_sub : ∀ (x y : Fin 24) (z : Fin 52),
    z ∈ f4ShortOut x y → z.1 < 24 ∨ 50 ≤ z.1 := by decide

private lemma f4ShortOut_mem_short : ∀ (a b : Fin 24) (m : Fin 52),
    (m.1 < 24 ∨ 50 ≤ m.1) →
    f4SCFast ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ m = if m ∈ f4ShortOut a b then 1 else 0 := by decide

private lemma f4ShortOut_spec (t r' : Fin 24) (f : Fin 52 → ZMod 2) :
    (∑ m : Fin 52, f m * f4SCFast ⟨t.1, by omega⟩ ⟨r'.1, by omega⟩ m) =
    ((f4ShortOut t r').map f).sum := by
  have hmem : ∀ (a b : Fin 24) (m : Fin 52),
      f4SCFast ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ m = if m ∈ f4ShortOut a b then 1 else 0 := by
    intro a b m
    by_cases hm : m.1 < 24 ∨ 50 ≤ m.1
    · exact f4ShortOut_mem_short a b m hm
    · have h0 : f4SCFast ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ m = 0 := by
        rw [← f4SC_eq_fast]
        exact f4SC_short_ideal ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ m (Or.inl b.2) (by omega) (by omega)
      have hnot : m ∉ f4ShortOut a b := fun h => hm (f4ShortOut_sub a b m h)
      rw [h0, if_neg hnot]
  have h1 : (∑ m : Fin 52, f m * f4SCFast ⟨t.1, by omega⟩ ⟨r'.1, by omega⟩ m) =
      ∑ m ∈ (f4ShortOut t r').toFinset, f m := by
    rw [← Finset.sum_subset (Finset.subset_univ (f4ShortOut t r').toFinset)]
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [hmem, if_pos (List.mem_toFinset.mp hm), mul_one]
    · intro m _ hm
      rw [hmem, if_neg (fun h => hm (List.mem_toFinset.mpr h)), mul_zero]
  rw [h1, List.sum_toFinset _ (f4ShortOut_nodup t r')]

private lemma f4Iso_check_short :
    ∀ (r r' k : Fin 24), f4Weight r' = f4Weight r →
      let (s, t, u) := f4Iso r
      ((f4ShortOut t r').map fun m =>
        f4SCFast ⟨s.1, by omega⟩ m ⟨k.1, by omega⟩).sum =
      if r' = r ∧ k = u then 1 else 0 := by decide

private lemma f4Iso_check_coroot :
    ∀ (r r' : Fin 24), f4Weight r' = f4Weight r →
      let (s, t, _) := f4Iso r
      ((f4ShortOut t r').map fun m => f4SCFast ⟨s.1, by omega⟩ m 50).sum = 0 ∧
      ((f4ShortOut t r').map fun m => f4SCFast ⟨s.1, by omega⟩ m 51).sum = 0 := by decide

private lemma f4Iso_sum_eq (r r' : Fin 24) (hw : f4Weight r' = f4Weight r) (k : Fin 52) :
    let (s, t, u) := f4Iso r
    (∑ m : Fin 52, f4SCFast ⟨s.1, by omega⟩ m k * f4SCFast ⟨t.1, by omega⟩ ⟨r'.1, by omega⟩ m) =
    if r' = r ∧ k.1 = u.1 then 1 else 0 := by
  rcases hiso : f4Iso r with ⟨s, t, u⟩
  dsimp only
  rw [f4ShortOut_spec t r' (fun m => f4SCFast ⟨s.1, by omega⟩ m k)]
  by_cases hk24 : k.1 < 24
  · have hc := f4Iso_check_short r r' ⟨k.1, hk24⟩ hw
    simp only [hiso] at hc
    simpa [Fin.ext_iff] using hc
  · by_cases hk50 : k.1 < 50
    · have h0 : ((f4ShortOut t r').map fun m => f4SCFast ⟨s.1, by omega⟩ m k).sum = 0 := by
        have hmem : ∀ m ∈ f4ShortOut t r', f4SCFast ⟨s.1, by omega⟩ m k = 0 := by
          intro m _
          rw [← f4SC_eq_fast, f4SC_symm]
          exact f4SC_short_ideal m ⟨s.1, by omega⟩ k (Or.inl s.2) (by omega) hk50
        generalize f4ShortOut t r' = l at hmem ⊢
        induction l with
        | nil => rfl
        | cons a tl ih =>
          simp only [List.map_cons, List.sum_cons, hmem a (List.mem_cons_self ..), zero_add]
          exact ih fun b hb => hmem b (List.mem_cons_of_mem _ hb)
      have hne : k.1 ≠ u.1 := by omega
      simp [h0, hne]
    · have hne : k.1 ≠ u.1 := by omega
      simp only [hne, and_false, ↓reduceIte]
      have hc := f4Iso_check_coroot r r' hw
      simp only [hiso] at hc
      have h50 := hc.1
      have h51 := hc.2
      have hk_cases : k = 50 ∨ k = 51 := by omega
      rcases hk_cases with rfl | rfl
      · exact h50
      · exact h51

private lemma f4_basis_br_eq (K : Type*) [CommRing K] [Algebra (ZMod 2) K]
    (i j k : Fin 52)
    (h1 : f4SCFast i j k = 1)
    (h0 : ∀ m : Fin 52, m ≠ k → f4SCFast i j m = 0) :
    bracketF4 K (basis K i) (basis K j) = basis K k := by
  funext m
  rw [bracketF4, chevalleyBracket_basis, f4SC_eq_fast]
  by_cases hmk : m = k
  · subst hmk; rw [h1, map_one, basis_apply_self]
  · rw [h0 m hmk, map_zero, basis_apply_ne K hmk]

private lemma f4_simple (K : Type) [Field K] [Algebra (ZMod 2) K] :
    ∀ J, IsSubIdeal K (bracketF4 K) (shortIdealF4 K) J → J = {0} ∨ J = shortIdealF4 K := by
  intro J hJ
  by_cases hJ0 : ∀ x ∈ J, x = 0
  · left
    ext x
    exact ⟨fun hx => hJ0 x hx, fun hx => by rw [hx]; exact hJ.2.1⟩
  · right
    have hex : ∃ x ∈ J, x ≠ 0 := by
      by_contra hall
      apply hJ0
      intro x hx
      by_contra hne
      exact hall ⟨x, hx, hne⟩
    rcases hex with ⟨x, hxJ, hxne⟩
    have hxS : x ∈ shortIdealF4 K := hJ.1 hxJ
    have h2K : ∀ a : K, a + a = 0 := by
      intro a
      have h : (1 : ZMod 2) + 1 = 0 := by decide
      have h1 : (1 : K) + 1 = 0 := by simpa using congrArg (algebraMap (ZMod 2) K) h
      have h2 := congrArg (· * a) h1
      simpa [add_mul] using h2
    -- Helper: if e_a ∈ J and [e_b, e_a] = e_c with b ∈ short, then e_c ∈ J
    have hstep_b : ∀ (b a c : Fin 52), (b.1 < 24 ∨ 50 ≤ b.1) → basis K a ∈ J →
        f4SCFast b a c = 1 → (∀ m : Fin 52, m ≠ c → f4SCFast b a m = 0) →
        basis K c ∈ J := by
      intro b a c hb ha h1 h0
      have hbr := hJ.2.2.2.2 _ (basis_mem_shortIdealF4 K b hb) _ ha
      rwa [f4_basis_br_eq K b a c h1 h0] at hbr
    -- First show `basis K 0 ∈ J`
    have he0 : basis K 0 ∈ J := by
      by_cases hroots : ∀ r : Fin 24, x ⟨r.1, by omega⟩ = 0
      · -- x is in span{e_50, e_51} and nonzero
        by_cases h51 : x 51 ≠ 0
        · have hbrJ : bracketF4 K (basis K 0) x ∈ J :=
            hJ.2.2.2.2 _ (basis_mem_shortIdealF4 K 0 (Or.inl (by omega))) x hxJ
          have hbr_eq : bracketF4 K (basis K 0) x = x 51 • basis K 0 := by
            funext k
            rw [bracketF4, chevalleyBracket_basis_left]
            simp only [Pi.smul_apply, smul_eq_mul, basis]
            rw [Finset.sum_eq_single 51]
            · by_cases hk0 : k = 0
              · subst hk0
                have hsc : f4SC 0 51 0 = 1 := by rw [f4SC_eq_fast]; decide
                simp [hsc]
              · simp only [hk0, ↓reduceIte, mul_zero]
                have hsc : f4SC 0 51 k = 0 := by
                  simp only [f4SC, show (0 : Fin 52).1 < 48 by omega,
                    show ¬ (51 : Fin 52).1 < 48 by omega, ↓reduceDIte, if_neg hk0]
                rw [hsc, map_zero, mul_zero]
            · intro j _ hj51
              by_cases hj24 : j.1 < 24
              · rw [hroots ⟨j.1, hj24⟩, zero_mul]
              · by_cases hj50 : j.1 < 50
                · rw [hxS j (by omega) hj50, zero_mul]
                · have hj50' : j = 50 := Fin.ext (by omega)
                  subst hj50'
                  have hsc : ∀ m : Fin 52, f4SCFast 0 50 m = 0 := by decide
                  rw [f4SC_eq_fast, hsc k, map_zero, mul_zero]
            · intro h; exact absurd (Finset.mem_univ 51) h
          have hsmul := hJ.2.2.2.1 (x 51)⁻¹ _ hbrJ
          rw [hbr_eq, smul_smul, inv_mul_cancel₀ h51, one_smul] at hsmul
          exact hsmul
        · have h50 : x 50 ≠ 0 := by
            intro h50_0
            apply hxne
            funext k
            by_cases hk24 : k.1 < 24
            · exact hroots ⟨k.1, hk24⟩
            · by_cases hk50 : k.1 < 50
              · exact hxS k (by omega) hk50
              · have : k = 50 ∨ k = 51 := by omega
                rcases this with rfl | rfl
                · exact h50_0
                · exact not_not.mp h51
          have hbrJ : bracketF4 K (basis K 9) x ∈ J :=
            hJ.2.2.2.2 _ (basis_mem_shortIdealF4 K 9 (Or.inl (by omega))) x hxJ
          have hbr_eq : bracketF4 K (basis K 9) x = x 50 • basis K 9 := by
            funext k
            rw [bracketF4, chevalleyBracket_basis_left]
            simp only [Pi.smul_apply, smul_eq_mul, basis]
            rw [Finset.sum_eq_single 50]
            · by_cases hk9 : k = 9
              · subst hk9
                have hsc : f4SC 9 50 9 = 1 := by rw [f4SC_eq_fast]; decide
                simp [hsc]
              · simp only [hk9, ↓reduceIte, mul_zero]
                have hsc : f4SC 9 50 k = 0 := by
                  simp only [f4SC, show (9 : Fin 52).1 < 48 by omega,
                    show ¬ (50 : Fin 52).1 < 48 by omega, ↓reduceDIte, if_neg hk9]
                rw [hsc, map_zero, mul_zero]
            · intro j _ hj50
              by_cases hj24 : j.1 < 24
              · rw [hroots ⟨j.1, hj24⟩, zero_mul]
              · by_cases hj50lt : j.1 < 50
                · rw [hxS j (by omega) hj50lt, zero_mul]
                · have hj51' : j = 51 := Fin.ext (by omega)
                  subst hj51'
                  rw [not_not.mp h51, zero_mul]
            · intro h; exact absurd (Finset.mem_univ 50) h
          have he9 : basis K 9 ∈ J := by
            have hsmul := hJ.2.2.2.1 (x 50)⁻¹ _ hbrJ
            rw [hbr_eq, smul_smul, inv_mul_cancel₀ h50, one_smul] at hsmul
            exact hsmul
          have he8 : basis K 8 ∈ J :=
            hstep_b 0 9 8 (Or.inl (by omega)) he9 (by decide) (by decide)
          exact hstep_b 22 8 0 (Or.inl (by omega)) he8 (by decide) (by decide)
      · -- Some short root r has x r ≠ 0; project onto its weight space and apply f4Iso r
        have hexr : ∃ r : Fin 24, x ⟨r.1, by omega⟩ ≠ 0 := by
          by_contra hall; apply hroots; intro r; by_contra hne; exact hall ⟨r, hne⟩
        rcases hexr with ⟨r, hxr⟩
        have hb50 : basis K 50 ∈ shortIdealF4 K := basis_mem_shortIdealF4 K 50 (Or.inr (by omega))
        have hb51 : basis K 51 ∈ shortIdealF4 K := basis_mem_shortIdealF4 K 51 (Or.inr (by omega))
        set d2x := bracketF4 K (basis K 50) x
        set d3x := bracketF4 K (basis K 51) x
        set d23x := bracketF4 K (basis K 50) d3x
        have hd2J : d2x ∈ J := hJ.2.2.2.2 _ hb50 x hxJ
        have hd3J : d3x ∈ J := hJ.2.2.2.2 _ hb51 x hxJ
        have hd23J : d23x ∈ J := hJ.2.2.2.2 _ hb50 d3x hd3J
        -- Weight-space projector y_w ∈ J matching weight of r
        have hproj : ∃ y ∈ J, ∀ k : Fin 52,
            y k = if hk : k.1 < 24 then
              if f4Weight ⟨k.1, hk⟩ = f4Weight r then x k else 0
            else 0 := by
          have hw_ne : f4Weight r ≠ (0, 0) := by
            have : ∀ a : Fin 24, f4Weight a ≠ (0, 0) := by decide
            exact this r
          have h50_zero : ∀ k : Fin 52, 50 ≤ k.1 → f4SCFast 50 k k = 0 ∧ f4SCFast 51 k k = 0 := by
            decide
          by_cases hw11 : f4Weight r = (1, 1)
          · refine ⟨d23x, hd23J, fun k => ?_⟩
            simp only [d23x, d3x]
            rw [f4_br_coroot_eq K 50 (by omega), f4_br_coroot_eq K 51 (by omega),
                f4SC_eq_fast, f4SC_eq_fast]
            by_cases hk : k.1 < 24
            · simp only [hk, ↓reduceDIte, hw11]
              have hval : f4Weight ⟨k.1, hk⟩ = (f4SCFast 50 k k, f4SCFast 51 k k) := rfl
              rw [hval]
              have ha : f4SCFast 50 k k = 0 ∨ f4SCFast 50 k k = 1 := by
                have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
                exact this _
              have hb : f4SCFast 51 k k = 0 ∨ f4SCFast 51 k k = 1 := by
                have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
                exact this _
              rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb]
            · simp only [hk, ↓reduceDIte]
              by_cases hk50 : k.1 < 50
              · rw [hxS k (by omega) hk50]; simp
              · have h0 := h50_zero k (by omega)
                simp [h0.1, h0.2]
          · by_cases hw10 : f4Weight r = (1, 0)
            · refine ⟨d2x + d23x, hJ.2.2.1 _ hd2J _ hd23J, fun k => ?_⟩
              simp only [Pi.add_apply, d2x, d23x, d3x]
              rw [f4_br_coroot_eq K 50 (by omega), f4_br_coroot_eq K 50 (by omega),
                  f4_br_coroot_eq K 51 (by omega), f4SC_eq_fast, f4SC_eq_fast]
              by_cases hk : k.1 < 24
              · simp only [hk, ↓reduceDIte, hw10]
                have hval : f4Weight ⟨k.1, hk⟩ = (f4SCFast 50 k k, f4SCFast 51 k k) := rfl
                rw [hval]
                have ha : f4SCFast 50 k k = 0 ∨ f4SCFast 50 k k = 1 := by
                  have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
                  exact this _
                have hb : f4SCFast 51 k k = 0 ∨ f4SCFast 51 k k = 1 := by
                  have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
                  exact this _
                rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, h2K]
              · simp only [hk, ↓reduceDIte]
                by_cases hk50 : k.1 < 50
                · rw [hxS k (by omega) hk50]; simp
                · have h0 := h50_zero k (by omega)
                  simp [h0.1, h0.2]
            · have hw01 : f4Weight r = (0, 1) := by
                rcases hwr : f4Weight r with ⟨a, b⟩
                rw [hwr] at hw_ne hw11 hw10
                have ha : a = 0 ∨ a = 1 := by
                  have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
                  exact this _
                have hb : b = 0 ∨ b = 1 := by
                  have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
                  exact this _
                rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp_all
              refine ⟨d3x + d23x, hJ.2.2.1 _ hd3J _ hd23J, fun k => ?_⟩
              simp only [Pi.add_apply, d23x, d3x]
              rw [f4_br_coroot_eq K 50 (by omega), f4_br_coroot_eq K 51 (by omega),
                  f4SC_eq_fast, f4SC_eq_fast]
              by_cases hk : k.1 < 24
              · simp only [hk, ↓reduceDIte, hw01]
                have hval : f4Weight ⟨k.1, hk⟩ = (f4SCFast 50 k k, f4SCFast 51 k k) := rfl
                rw [hval]
                have ha : f4SCFast 50 k k = 0 ∨ f4SCFast 50 k k = 1 := by
                  have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
                  exact this _
                have hb : f4SCFast 51 k k = 0 ∨ f4SCFast 51 k k = 1 := by
                  have : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
                  exact this _
                rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [ha, hb, h2K]
              · simp only [hk, ↓reduceDIte]
                by_cases hk50 : k.1 < 50
                · rw [hxS k (by omega) hk50]; simp
                · have h0 := h50_zero k (by omega)
                  simp [h0.1, h0.2]
        rcases hproj with ⟨y, hyJ, hy_eq⟩
        rcases hiso : f4Iso r with ⟨s, t, u⟩
        set z := bracketF4 K (basis K ⟨s.1, by omega⟩)
                  (bracketF4 K (basis K ⟨t.1, by omega⟩) y)
        have hzJ : z ∈ J :=
          hJ.2.2.2.2 _ (basis_mem_shortIdealF4 K ⟨s.1, by omega⟩ (Or.inl s.2)) _
            (hJ.2.2.2.2 _ (basis_mem_shortIdealF4 K ⟨t.1, by omega⟩ (Or.inl t.2)) y hyJ)
        have hz_eq : z = x ⟨r.1, by omega⟩ • basis K ⟨u.1, by omega⟩ := by
          funext k
          simp only [z, Pi.smul_apply, smul_eq_mul]
          rw [bracketF4, chevalleyBracket_basis_left]
          simp_rw [chevalleyBracket_basis_left, my_sum_mul]
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single (⟨r.1, by omega⟩ : Fin 52)]
          · have hterm : ∀ r' : Fin 24, f4Weight r' = f4Weight r →
                (∑ m : Fin 52,
                  y ⟨r'.1, by omega⟩ * algebraMap (ZMod 2) K (f4SC ⟨t.1, by omega⟩ ⟨r'.1, by omega⟩ m) *
                  algebraMap (ZMod 2) K (f4SC ⟨s.1, by omega⟩ m k)) =
                y ⟨r'.1, by omega⟩ * algebraMap (ZMod 2) K
                  (if r' = r ∧ k.1 = u.1 then (1 : ZMod 2) else 0) := by
              intro r' hr'w
              have h1 : (∑ m : Fin 52,
                  y ⟨r'.1, by omega⟩ * algebraMap (ZMod 2) K (f4SC ⟨t.1, by omega⟩ ⟨r'.1, by omega⟩ m) *
                  algebraMap (ZMod 2) K (f4SC ⟨s.1, by omega⟩ m k)) =
                y ⟨r'.1, by omega⟩ * algebraMap (ZMod 2) K
                  (∑ m : Fin 52, f4SCFast ⟨s.1, by omega⟩ m k *
                    f4SCFast ⟨t.1, by omega⟩ ⟨r'.1, by omega⟩ m) := by
                rw [map_sum, my_mul_sum]
                refine Finset.sum_congr rfl fun m _ => ?_
                rw [f4SC_eq_fast, f4SC_eq_fast, map_mul, mul_assoc,
                    mul_comm (algebraMap (ZMod 2) K (f4SCFast ⟨t.1, by omega⟩ ⟨r'.1, by omega⟩ m))]
              rw [h1]
              have hsum := f4Iso_sum_eq r r' hr'w k
              simp only [hiso] at hsum
              rw [hsum]
            rw [hterm r rfl, hy_eq ⟨r.1, by omega⟩]
            simp only [r.2, ↓reduceDIte, ↓reduceIte, true_and, Fin.eta]
            by_cases hku : k = ⟨u.1, by omega⟩
            · subst hku; simp [basis]
            · have hku' : k.1 ≠ u.1 := fun h => hku (Fin.ext h)
              simp [basis, hku, hku']
          · intro j _ hjr
            by_cases hj24 : j.1 < 24
            · by_cases hjw : f4Weight ⟨j.1, hj24⟩ = f4Weight r
              · have hne : (⟨j.1, hj24⟩ : Fin 24) ≠ r := fun h =>
                  hjr (Fin.ext (congrArg (fun x : Fin 24 => x.1) h))
                have h1 : (∑ m : Fin 52,
                    y j * algebraMap (ZMod 2) K (f4SC ⟨t.1, by omega⟩ j m) *
                    algebraMap (ZMod 2) K (f4SC ⟨s.1, by omega⟩ m k)) =
                  y j * algebraMap (ZMod 2) K
                    (∑ m : Fin 52, f4SCFast ⟨s.1, by omega⟩ m k *
                      f4SCFast ⟨t.1, by omega⟩ j m) := by
                  rw [map_sum, my_mul_sum]
                  refine Finset.sum_congr rfl fun m _ => ?_
                  rw [f4SC_eq_fast, f4SC_eq_fast, map_mul, mul_assoc,
                      mul_comm (algebraMap (ZMod 2) K (f4SCFast ⟨t.1, by omega⟩ j m))]
                rw [h1]
                have hsum := f4Iso_sum_eq r ⟨j.1, hj24⟩ hjw k
                simp only [hiso, hne, false_and, ↓reduceIte] at hsum
                rw [hsum, map_zero, mul_zero]
              · have hyj : y j = 0 := by rw [hy_eq j]; simp [hj24, hjw]
                simp [hyj]
            · have hyj : y j = 0 := by rw [hy_eq j]; simp [hj24]
              simp [hyj]
          · intro h; exact absurd (Finset.mem_univ _) h
        have heu : basis K ⟨u.1, by omega⟩ ∈ J := by
          have hsmul := hJ.2.2.2.1 (x ⟨r.1, by omega⟩)⁻¹ _ hzJ
          rw [hz_eq, smul_smul, inv_mul_cancel₀ hxr, one_smul] at hsmul
          exact hsmul
        have hu_cases : u = 0 ∨ u = 1 ∨ u = 8 := by
          have : ∀ a : Fin 24, (f4Iso a).2.2 = 0 ∨ (f4Iso a).2.2 = 1 ∨ (f4Iso a).2.2 = 8 := by
            decide
          have := this r
          rwa [hiso] at this
        rcases hu_cases with rfl | rfl | rfl
        · exact heu
        · have he9 : basis K 9 ∈ J :=
            hstep_b 8 1 9 (Or.inl (by omega)) heu (by decide) (by decide)
          have he8 : basis K 8 ∈ J :=
            hstep_b 0 9 8 (Or.inl (by omega)) he9 (by decide) (by decide)
          exact hstep_b 22 8 0 (Or.inl (by omega)) he8 (by decide) (by decide)
        · exact hstep_b 22 8 0 (Or.inl (by omega)) heu (by decide) (by decide)
    -- From `basis K 0 ∈ J`, span all 24 short roots via the depth-3 BFS tree + coroots 50, 51
    have he8 : basis K 8 ∈ J := hstep_b 9 0 8 (Or.inl (by omega)) he0 (by decide) (by decide)
    have he10 : basis K 10 ∈ J := hstep_b 11 0 10 (Or.inl (by omega)) he0 (by decide) (by decide)
    have he12 : basis K 12 ∈ J := hstep_b 13 0 12 (Or.inl (by omega)) he0 (by decide) (by decide)
    have he14 : basis K 14 ∈ J := hstep_b 15 0 14 (Or.inl (by omega)) he0 (by decide) (by decide)
    have he16 : basis K 16 ∈ J := hstep_b 17 0 16 (Or.inl (by omega)) he0 (by decide) (by decide)
    have he18 : basis K 18 ∈ J := hstep_b 19 0 18 (Or.inl (by omega)) he0 (by decide) (by decide)
    have he20 : basis K 20 ∈ J := hstep_b 21 0 20 (Or.inl (by omega)) he0 (by decide) (by decide)
    have he22 : basis K 22 ∈ J := hstep_b 23 0 22 (Or.inl (by omega)) he0 (by decide) (by decide)
    have he9 : basis K 9 ∈ J := hstep_b 1 8 9 (Or.inl (by omega)) he8 (by decide) (by decide)
    have he6 : basis K 6 ∈ J := hstep_b 15 8 6 (Or.inl (by omega)) he8 (by decide) (by decide)
    have he4 : basis K 4 ∈ J := hstep_b 19 8 4 (Or.inl (by omega)) he8 (by decide) (by decide)
    have he2 : basis K 2 ∈ J := hstep_b 21 8 2 (Or.inl (by omega)) he8 (by decide) (by decide)
    have he11 : basis K 11 ∈ J := hstep_b 1 10 11 (Or.inl (by omega)) he10 (by decide) (by decide)
    have he3 : basis K 3 ∈ J := hstep_b 23 10 3 (Or.inl (by omega)) he10 (by decide) (by decide)
    have he13 : basis K 13 ∈ J := hstep_b 1 12 13 (Or.inl (by omega)) he12 (by decide) (by decide)
    have he5 : basis K 5 ∈ J := hstep_b 23 12 5 (Or.inl (by omega)) he12 (by decide) (by decide)
    have he15 : basis K 15 ∈ J := hstep_b 1 14 15 (Or.inl (by omega)) he14 (by decide) (by decide)
    have he17 : basis K 17 ∈ J := hstep_b 1 16 17 (Or.inl (by omega)) he16 (by decide) (by decide)
    have he7 : basis K 7 ∈ J := hstep_b 23 16 7 (Or.inl (by omega)) he16 (by decide) (by decide)
    have he19 : basis K 19 ∈ J := hstep_b 1 18 19 (Or.inl (by omega)) he18 (by decide) (by decide)
    have he21 : basis K 21 ∈ J := hstep_b 1 20 21 (Or.inl (by omega)) he20 (by decide) (by decide)
    have he23 : basis K 23 ∈ J := hstep_b 1 22 23 (Or.inl (by omega)) he22 (by decide) (by decide)
    have he1 : basis K 1 ∈ J := hstep_b 23 9 1 (Or.inl (by omega)) he9 (by decide) (by decide)
    have he50 : basis K 50 ∈ J := hstep_b 0 1 50 (Or.inl (by omega)) he1 (by decide) (by decide)
    have he51 : basis K 51 ∈ J := hstep_b 9 22 51 (Or.inl (by omega)) he22 (by decide) (by decide)
    have hall_basis : ∀ i : Fin 52, (i.1 < 24 ∨ 50 ≤ i.1) → basis K i ∈ J := by
      intro i hi
      rcases i with ⟨i, hilt⟩
      match i with
      | 0 => exact he0 | 1 => exact he1 | 2 => exact he2 | 3 => exact he3
      | 4 => exact he4 | 5 => exact he5 | 6 => exact he6 | 7 => exact he7
      | 8 => exact he8 | 9 => exact he9 | 10 => exact he10 | 11 => exact he11
      | 12 => exact he12 | 13 => exact he13 | 14 => exact he14 | 15 => exact he15
      | 16 => exact he16 | 17 => exact he17 | 18 => exact he18 | 19 => exact he19
      | 20 => exact he20 | 21 => exact he21 | 22 => exact he22 | 23 => exact he23
      | 50 => exact he50 | 51 => exact he51
      | 24 | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38 | 39
      | 40 | 41 | 42 | 43 | 44 | 45 | 46 | 47 | 48 | 49 => simp at hi
      | n + 52 => omega
    ext y
    constructor
    · exact fun hy => hJ.1 hy
    · intro hy
      rw [eq_sum_smul_basis y]
      refine subIdeal_sum_mem hJ Finset.univ _ fun i _ => ?_
      by_cases hi : i.1 < 24 ∨ 50 ≤ i.1
      · exact hJ.2.2.2.1 (y i) _ (hall_basis i hi)
      · have hyi : y i = 0 := hy i (by omega) (by omega)
        rw [hyi, zero_smul]
        exact hJ.2.1

/-- 48 unique-support centralizer witnesses `(j, k)` for roots `0..47` of `F₄`. -/
private def f4CentWit (i : Fin 48) : Fin 24 × Fin 48 :=
  match i.1 with
  | 0 => (9, 8) | 1 => (8, 9) | 2 => (10, 8) | 3 => (8, 10)
  | 4 => (12, 8) | 5 => (8, 12) | 6 => (16, 8) | 7 => (8, 16)
  | 8 => (1, 9) | 9 => (0, 8) | 10 => (1, 11) | 11 => (0, 10)
  | 12 => (1, 13) | 13 => (0, 12) | 14 => (1, 15) | 15 => (0, 14)
  | 16 => (1, 17) | 17 => (0, 16) | 18 => (1, 19) | 19 => (0, 18)
  | 20 => (1, 21) | 21 => (0, 20) | 22 => (1, 23) | 23 => (0, 22)
  | 24 => (1, 2) | 25 => (0, 2) | 26 => (1, 3) | 27 => (0, 3)
  | 28 => (1, 4) | 29 => (0, 4) | 30 => (1, 5) | 31 => (0, 5)
  | 32 => (1, 6) | 33 => (0, 6) | 34 => (1, 7) | 35 => (0, 7)
  | 36 => (3, 4) | 37 => (2, 4) | 38 => (3, 5) | 39 => (2, 5)
  | 40 => (3, 6) | 41 => (2, 6) | 42 => (3, 7) | 43 => (2, 7)
  | 44 => (5, 6) | 45 => (4, 6) | 46 => (5, 7) | _ => (4, 7)

private lemma f4CentWit_check :
    ∀ (i : Fin 48) (i' : Fin 52),
      let (j, k) := f4CentWit i
      f4SCFast i' ⟨j.1, by omega⟩ ⟨k.1, by omega⟩ =
        if i'.1 = i.1 then (1 : ZMod 2) else 0 := by decide

private lemma f4_cent_zero (K : Type) [Field K] [Algebra (ZMod 2) K]
    (x : Fin 52 → K) (hx : ∀ y ∈ shortIdealF4 K, bracketF4 K x y = 0) : x = 0 := by
  have hstep : ∀ (j k : Fin 52), (j.1 < 24 ∨ 50 ≤ j.1) →
      ∑ i : Fin 52, x i * algebraMap (ZMod 2) K (f4SCFast i j k) = 0 := by
    intro j k hj
    have h := congrFun (hx (basis K j) (basis_mem_shortIdealF4 K j hj)) k
    rw [bracketF4, chevalleyBracket_basis_right] at h
    simpa only [f4SC_eq_fast, Pi.zero_apply] using h
  have hroots : ∀ i : Fin 48, x ⟨i.1, by omega⟩ = 0 := by
    intro i
    rcases hw : f4CentWit i with ⟨j, k⟩
    have h := hstep ⟨j.1, by omega⟩ ⟨k.1, by omega⟩ (Or.inl j.2)
    rw [Finset.sum_eq_single (⟨i.1, by omega⟩ : Fin 52)] at h
    · have hci := f4CentWit_check i ⟨i.1, by omega⟩
      simp only [hw, ↓reduceIte] at hci
      rw [hci, map_one, mul_one] at h
      exact h
    · intro a _ ha
      have hca := f4CentWit_check i a
      have hne : a.1 ≠ i.1 := fun hval => ha (Fin.ext hval)
      simp only [hw, hne, ↓reduceIte] at hca
      rw [hca, map_zero, mul_zero]
    · intro h0; exact absurd (Finset.mem_univ _) h0
  have hcor : ∀ j : Fin 24,
      x 48 * algebraMap (ZMod 2) K (f4SCFast 48 ⟨j.1, by omega⟩ ⟨j.1, by omega⟩) +
      x 49 * algebraMap (ZMod 2) K (f4SCFast 49 ⟨j.1, by omega⟩ ⟨j.1, by omega⟩) +
      x 50 * algebraMap (ZMod 2) K (f4SCFast 50 ⟨j.1, by omega⟩ ⟨j.1, by omega⟩) +
      x 51 * algebraMap (ZMod 2) K (f4SCFast 51 ⟨j.1, by omega⟩ ⟨j.1, by omega⟩) = 0 := by
    intro j
    have h := hstep ⟨j.1, by omega⟩ ⟨j.1, by omega⟩ (Or.inl j.2)
    have hsub :
        (∑ i : Fin 52, x i * algebraMap (ZMod 2) K (f4SCFast i ⟨j.1, by omega⟩ ⟨j.1, by omega⟩)) =
        ∑ d : Fin 4, x ⟨48 + d.1, by omega⟩ *
          algebraMap (ZMod 2) K (f4SCFast ⟨48 + d.1, by omega⟩ ⟨j.1, by omega⟩ ⟨j.1, by omega⟩) := by
      rw [← Finset.sum_subset (Finset.subset_univ
        (Finset.image (fun d : Fin 4 => (⟨48 + d.1, by omega⟩ : Fin 52)) Finset.univ))]
      · rw [Finset.sum_image]
        intro d₁ _ d₂ _ h; exact Fin.ext (by have := congrArg (fun x : Fin 52 => x.1) h; dsimp only at this; omega)
      · intro i _ hi
        have hi48 : i.1 < 48 := by
          by_contra hge
          apply hi
          exact Finset.mem_image.mpr ⟨⟨i.1 - 48, by omega⟩, Finset.mem_univ _,
            Fin.ext (by simp; omega)⟩
        rw [hroots ⟨i.1, hi48⟩, zero_mul]
    rw [hsub, my_fin4_sum] at h
    exact h
  have h51 : x 51 = 0 := by
    have h := hcor 0
    change x 48 * algebraMap (ZMod 2) K (f4SCFast 48 0 0) +
           x 49 * algebraMap (ZMod 2) K (f4SCFast 49 0 0) +
           x 50 * algebraMap (ZMod 2) K (f4SCFast 50 0 0) +
           x 51 * algebraMap (ZMod 2) K (f4SCFast 51 0 0) = 0 at h
    have h0 : f4SCFast 48 0 0 = 0 ∧ f4SCFast 49 0 0 = 0 ∧
              f4SCFast 50 0 0 = 0 ∧ f4SCFast 51 0 0 = 1 := by decide
    simp only [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, map_zero, map_one, mul_zero, mul_one, zero_add] at h
    exact h
  have h50 : x 50 = 0 := by
    have h := hcor 9
    change x 48 * algebraMap (ZMod 2) K (f4SCFast 48 9 9) +
           x 49 * algebraMap (ZMod 2) K (f4SCFast 49 9 9) +
           x 50 * algebraMap (ZMod 2) K (f4SCFast 50 9 9) +
           x 51 * algebraMap (ZMod 2) K (f4SCFast 51 9 9) = 0 at h
    have h0 : f4SCFast 48 9 9 = 0 ∧ f4SCFast 49 9 9 = 0 ∧
              f4SCFast 50 9 9 = 1 ∧ f4SCFast 51 9 9 = 0 := by decide
    simp only [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, map_zero, map_one, mul_zero, mul_one,
      zero_add, add_zero] at h
    exact h
  have h48 : x 48 = 0 := by
    have h := hcor 2
    change x 48 * algebraMap (ZMod 2) K (f4SCFast 48 2 2) +
           x 49 * algebraMap (ZMod 2) K (f4SCFast 49 2 2) +
           x 50 * algebraMap (ZMod 2) K (f4SCFast 50 2 2) +
           x 51 * algebraMap (ZMod 2) K (f4SCFast 51 2 2) = 0 at h
    have h0 : f4SCFast 48 2 2 = 1 ∧ f4SCFast 49 2 2 = 0 ∧
              f4SCFast 50 2 2 = 0 ∧ f4SCFast 51 2 2 = 1 := by decide
    simp only [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, h51, map_zero, map_one, mul_zero, mul_one,
      add_zero] at h
    exact h
  have h49 : x 49 = 0 := by
    have h := hcor 6
    change x 48 * algebraMap (ZMod 2) K (f4SCFast 48 6 6) +
           x 49 * algebraMap (ZMod 2) K (f4SCFast 49 6 6) +
           x 50 * algebraMap (ZMod 2) K (f4SCFast 50 6 6) +
           x 51 * algebraMap (ZMod 2) K (f4SCFast 51 6 6) = 0 at h
    have h0 : f4SCFast 48 6 6 = 0 ∧ f4SCFast 49 6 6 = 1 ∧
              f4SCFast 50 6 6 = 0 ∧ f4SCFast 51 6 6 = 1 := by decide
    simp only [h0.1, h0.2.1, h0.2.2.1, h0.2.2.2, h51, map_zero, map_one, mul_zero, mul_one,
      zero_add, add_zero] at h
    exact h
  funext k
  by_cases hk48 : k.1 < 48
  · exact hroots ⟨k.1, hk48⟩
  · have : k = 48 ∨ k = 49 ∨ k = 50 ∨ k = 51 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact h48
    · exact h49
    · exact h50
    · exact h51

private lemma f4_all (K : Type) [Field K] [Algebra (ZMod 2) K] :
    IsLieBracket K (bracketF4 K) ∧
    IsLieEndo K (bracketF4 K) (dSigmaF4 K) ∧
    (∀ x, dSigmaF4 K (dSigmaF4 K x) = 0) ∧
    {x | dSigmaF4 K x = 0} = shortIdealF4 K ∧
    Set.range (dSigmaF4 K) = shortIdealF4 K ∧
    (∀ (θ : K ≃+* K) (x : Fin 52 → K), dSigmaF4 K (fun i => θ (x i)) = x → x = 0) ∧
    IsLieIdeal K (bracketF4 K) (shortIdealF4 K) ∧
    (∃ x ∈ shortIdealF4 K, ∃ y ∈ shortIdealF4 K, bracketF4 K x y ≠ 0) ∧
    (∀ J, IsSubIdeal K (bracketF4 K) (shortIdealF4 K) J → J = {0} ∨ J = shortIdealF4 K) ∧
    (∀ J, IsLieIdeal K (bracketF4 K) J → J = {0} ∨ J = shortIdealF4 K ∨ J = Set.univ) ∧
    (∀ φ, IsLieAut K (bracketF4 K) φ → ∀ x, x ∈ shortIdealF4 K ↔ φ x ∈ shortIdealF4 K) := by
  have hbr := chevalleyBracket_isLieBracket 2 52 f4SC K f4SC_diag f4SC_skew f4SC_jacobi
  have hendo := dSigmaF4_isLieEndo K
  have hker := dSigmaF4_ker K
  have him := dSigmaF4_range K
  have hideal := shortIdealF4_isLieIdeal K
  have hsimp := f4_simple K
  have hUA := ideal_unique_and_aut_invariant hbr hendo hker him hideal hsimp (f4_cent_zero K)
    ⟨basis K 0, basis_mem_shortIdealF4 K 0 (Or.inl (by omega)), fun h =>
      one_ne_zero (congrFun h 0)⟩
    ⟨basis K 24, fun h => one_ne_zero (h 24 (by omega) (by omega))⟩
  refine ⟨hbr, hendo, dSigmaF4_sq K, hker, him,
          fun θ x h => semilinear_fixed_eq_zero (dSigmaF4 K) (dSigmaF4_sq K)
            (dSigmaF4_comm_aut K) θ x h,
          hideal, ?_, hsimp, hUA.1, hUA.2⟩
  refine ⟨basis K 0, basis_mem_shortIdealF4 K 0 (Or.inl (by omega)),
          basis K 1, basis_mem_shortIdealF4 K 1 (Or.inl (by omega)), ?_⟩
  intro h
  have h50 := congrFun h 50
  rw [bracketF4, chevalleyBracket_basis, f4SC_eq_fast] at h50
  have hsc : f4SCFast 0 1 50 = 1 := by decide
  rw [hsc, map_one] at h50
  exact one_ne_zero h50

/-! ### Part 5: Main Theorem -/

theorem solution :
    (∀ (K : Type) [Field K] [Algebra (ZMod 2) K],
      IsLieBracket K (bracketB2 K) ∧
      IsLieEndo K (bracketB2 K) (dSigmaB2 K) ∧
      (∀ x, dSigmaB2 K (dSigmaB2 K x) = 0) ∧
      {x | dSigmaB2 K x = 0} = shortIdealB2 K ∧
      Set.range (dSigmaB2 K) = shortIdealB2 K ∧
      (∀ (θ : K ≃+* K) (x : Fin 10 → K), dSigmaB2 K (fun i => θ (x i)) = x → x = 0) ∧
      IsLieIdeal K (bracketB2 K) (shortIdealB2 K) ∧
      (∃ x ∈ shortIdealB2 K, ∃ y ∈ shortIdealB2 K, bracketB2 K x y ≠ 0) ∧
      (∀ x ∈ shortIdealB2 K, ∀ y ∈ shortIdealB2 K, ∀ z ∈ shortIdealB2 K,
        bracketB2 K x (bracketB2 K y z) = 0)) ∧
    (∀ (L : Type) [Field L] [Algebra (ZMod 3) L],
      IsLieBracket L (bracketG2 L) ∧
      IsLieEndo L (bracketG2 L) (dSigmaG2 L) ∧
      (∀ x, dSigmaG2 L (dSigmaG2 L x) = 0) ∧
      {x | dSigmaG2 L x = 0} = shortIdealG2 L ∧
      Set.range (dSigmaG2 L) = shortIdealG2 L ∧
      (∀ (θ : L ≃+* L) (x : Fin 14 → L), dSigmaG2 L (fun i => θ (x i)) = x → x = 0) ∧
      IsLieIdeal L (bracketG2 L) (shortIdealG2 L) ∧
      (∃ x ∈ shortIdealG2 L, ∃ y ∈ shortIdealG2 L, bracketG2 L x y ≠ 0) ∧
      (∀ J, IsSubIdeal L (bracketG2 L) (shortIdealG2 L) J → J = {0} ∨ J = shortIdealG2 L) ∧
      (∀ J, IsLieIdeal L (bracketG2 L) J → J = {0} ∨ J = shortIdealG2 L ∨ J = Set.univ) ∧
      (∀ φ, IsLieAut L (bracketG2 L) φ → ∀ x, x ∈ shortIdealG2 L ↔ φ x ∈ shortIdealG2 L)) ∧
    (∀ (K : Type) [Field K] [Algebra (ZMod 2) K],
      IsLieBracket K (bracketF4 K) ∧
      IsLieEndo K (bracketF4 K) (dSigmaF4 K) ∧
      (∀ x, dSigmaF4 K (dSigmaF4 K x) = 0) ∧
      {x | dSigmaF4 K x = 0} = shortIdealF4 K ∧
      Set.range (dSigmaF4 K) = shortIdealF4 K ∧
      (∀ (θ : K ≃+* K) (x : Fin 52 → K), dSigmaF4 K (fun i => θ (x i)) = x → x = 0) ∧
      IsLieIdeal K (bracketF4 K) (shortIdealF4 K) ∧
      (∃ x ∈ shortIdealF4 K, ∃ y ∈ shortIdealF4 K, bracketF4 K x y ≠ 0) ∧
      (∀ J, IsSubIdeal K (bracketF4 K) (shortIdealF4 K) J → J = {0} ∨ J = shortIdealF4 K) ∧
      (∀ J, IsLieIdeal K (bracketF4 K) J → J = {0} ∨ J = shortIdealF4 K ∨ J = Set.univ) ∧
      (∀ φ, IsLieAut K (bracketF4 K) φ → ∀ x, x ∈ shortIdealF4 K ↔ φ x ∈ shortIdealF4 K)) :=
  ⟨fun K _ _ => b2_all K, fun L _ _ => g2_all L, fun K _ _ => f4_all K⟩

end

end OMA.S_mo_435262

theorem OMA.solution : type_of% @OMA.S_mo_435262.main :=
  OMA.S_mo_435262.solution
