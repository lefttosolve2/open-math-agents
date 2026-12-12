import OMAStatements.S_mo_324831

namespace OMA.S_mo_324831

/-! ### Elementary `CommRing` helper lemmas (zero extra imports) -/

private theorem add_left_cancel' {K : Type} [CommRing K] {a b c : K}
    (h : c + a = c + b) : a = b :=
  calc a = 0 + a := (zero_add a).symm
    _ = (-c + c) + a := by rw [neg_add_cancel]
    _ = -c + (c + a) := add_assoc (-c) c a
    _ = -c + (c + b) := by rw [h]
    _ = (-c + c) + b := (add_assoc (-c) c b).symm
    _ = 0 + b := by rw [neg_add_cancel]
    _ = b := zero_add b

private theorem neg_eq_of_add_eq_zero' {K : Type} [CommRing K] {a b : K}
    (h : a + b = 0) : -a = b :=
  add_left_cancel' (c := a) (by rw [add_neg_cancel, h])

private theorem neg_zero' {K : Type} [CommRing K] : -(0 : K) = 0 :=
  neg_eq_of_add_eq_zero' (add_zero 0)

private theorem neg_neg' {K : Type} [CommRing K] (a : K) : -(-a) = a :=
  neg_eq_of_add_eq_zero' (neg_add_cancel a)

private theorem neg_mul' {K : Type} [CommRing K] (a b : K) : (-a) * b = -(a * b) := by
  have h : a * b + (-a) * b = 0 := by
    rw [← right_distrib, add_neg_cancel, zero_mul]
  exact (neg_eq_of_add_eq_zero' h).symm

private theorem mul_neg' {K : Type} [CommRing K] (a b : K) : a * (-b) = -(a * b) := by
  rw [mul_comm, neg_mul', mul_comm]

private theorem neg_add' {K : Type} [CommRing K] (a b : K) : -(a + b) = -a + -b := by
  apply neg_eq_of_add_eq_zero'
  calc (a + b) + (-a + -b) = ((a + b) + -a) + -b := (add_assoc (a + b) (-a) (-b)).symm
    _ = ((b + a) + -a) + -b := by rw [add_comm a b]
    _ = (b + (a + -a)) + -b := by rw [add_assoc b a (-a)]
    _ = (b + 0) + -b := by rw [add_neg_cancel]
    _ = b + -b := by rw [add_zero]
    _ = 0 := add_neg_cancel b

private theorem mul_sub' {K : Type} [CommRing K] (a b c : K) :
    a * (b - c) = a * b - a * c := by
  rw [sub_eq_add_neg, left_distrib, mul_neg', ← sub_eq_add_neg]

private theorem sub_mul' {K : Type} [CommRing K] (a b c : K) :
    (a - b) * c = a * c - b * c := by
  rw [sub_eq_add_neg, right_distrib, neg_mul', ← sub_eq_add_neg]

private theorem mul_left_cancel_of_inv {K : Type} [CommRing K] {a aInv x y : K}
    (hinv : a * aInv = 1) (h : a * x = a * y) : x = y :=
  calc x = 1 * x := (one_mul x).symm
    _ = (aInv * a) * x := by rw [mul_comm aInv a, hinv]
    _ = aInv * (a * x) := mul_assoc aInv a x
    _ = aInv * (a * y) := by rw [h]
    _ = (aInv * a) * y := (mul_assoc aInv a y).symm
    _ = 1 * y := by rw [mul_comm aInv a, hinv]
    _ = y := one_mul y

private theorem mul4_rearr {K : Type} [CommRing K] (a b c d : K) :
    (a * b) * (c * d) = (a * c) * (b * d) :=
  calc (a * b) * (c * d) = a * (b * (c * d)) := mul_assoc a b (c * d)
    _ = a * ((b * c) * d) := by rw [mul_assoc b c d]
    _ = a * ((c * b) * d) := by rw [mul_comm b c]
    _ = a * (c * (b * d)) := by rw [mul_assoc c b d]
    _ = (a * c) * (b * d) := (mul_assoc a c (b * d)).symm

private theorem add4_rearr {K : Type} [CommRing K] (a b c d : K) :
    (a + b) + (c + d) = (a + c) + (b + d) :=
  calc (a + b) + (c + d) = a + (b + (c + d)) := add_assoc a b (c + d)
    _ = a + ((b + c) + d) := by rw [add_assoc b c d]
    _ = a + ((c + b) + d) := by rw [add_comm b c]
    _ = a + (c + (b + d)) := by rw [add_assoc c b d]
    _ = (a + c) + (b + d) := (add_assoc a c (b + d)).symm

private theorem cancel_pair {K : Type} [CommRing K] (X1 X2 X3 X4 Y1 Y2 : K) :
    ((X1 + X2) + (X3 + X4)) + ((-X1 + -Y1) + (-Y2 + -X4)) =
      (X2 + -Y1) + (-Y2 + X3) :=
  calc ((X1 + X2) + (X3 + X4)) + ((-X1 + -Y1) + (-Y2 + -X4))
      = ((X1 + X2) + (-X1 + -Y1)) + ((X3 + X4) + (-Y2 + -X4)) := add4_rearr _ _ _ _
    _ = ((X1 + -X1) + (X2 + -Y1)) + ((X3 + -Y2) + (X4 + -X4)) := by
          rw [add4_rearr X1 X2 (-X1) (-Y1), add4_rearr X3 X4 (-Y2) (-X4)]
    _ = (0 + (X2 + -Y1)) + ((X3 + -Y2) + 0) := by rw [add_neg_cancel, add_neg_cancel]
    _ = (X2 + -Y1) + (-Y2 + X3) := by rw [zero_add, add_zero, add_comm X3 (-Y2)]

/-! ### Part 1: General Central-Extension Splitting -/

private theorem group_hom_one {A B : Type} [Group A] [Group B] (f : A → B)
    (hf : ∀ x y, f (x * y) = f x * f y) : f 1 = 1 := by
  have h : f 1 * f 1 = f 1 := by rw [← hf, one_mul]
  calc f 1 = (f 1)⁻¹ * (f 1 * f 1) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    _ = (f 1)⁻¹ * f 1 := by rw [h]
    _ = 1 := inv_mul_cancel (f 1)

private theorem group_hom_inv {A B : Type} [Group A] [Group B] (f : A → B)
    (hf : ∀ x y, f (x * y) = f x * f y) (a : A) : f a⁻¹ = (f a)⁻¹ := by
  have h : f a * f a⁻¹ = 1 := by rw [← hf, mul_inv_cancel, group_hom_one f hf]
  calc f a⁻¹ = (f a)⁻¹ * (f a * f a⁻¹) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    _ = (f a)⁻¹ * 1 := by rw [h]
    _ = (f a)⁻¹ := mul_one _

private theorem part1 :
    ∀ (G Z M : Type) [Group G] [Group Z] [Group M]
      (ι : Z → M) (π : M → G) (s : G → M),
      (∀ z₁ z₂, ι (z₁ * z₂) = ι z₁ * ι z₂) →
      (∀ z₁ z₂, ι z₁ = ι z₂ → z₁ = z₂) →
      (∀ z m, ι z * m = m * ι z) →
      (∀ m₁ m₂, π (m₁ * m₂) = π m₁ * π m₂) →
      (∀ m, π m = 1 ↔ ∃ z, ι z = m) →
      (∀ g₁ g₂, s (g₁ * g₂) = s g₁ * s g₂) →
      (∀ g, π (s g) = g) →
      let Φ : G × Z → M := fun p => s p.1 * ι p.2
      (∀ p₁ p₂ : G × Z, Φ (p₁.1 * p₂.1, p₁.2 * p₂.2) = Φ p₁ * Φ p₂) ∧
      (∀ p₁ p₂ : G × Z, Φ p₁ = Φ p₂ → p₁ = p₂) ∧
      (∀ m : M, ∃ p : G × Z, Φ p = m) ∧
      (∀ (ν : M → Z) (detG : G → Z),
        (∀ m₁ m₂, ν (m₁ * m₂) = ν m₁ * ν m₂) →
        (∀ z, ν (ι z) = z * z) →
        (∀ g, ν (s g) = detG g) →
        ∀ p : G × Z, ν (Φ p) = 1 ↔ detG p.1 * (p.2 * p.2) = 1) := by
  intro G Z M _ _ _ ι π s hι_mul hι_inj hι_cent hπ_mul hker hs_mul hsec
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p₁ p₂
    calc s (p₁.1 * p₂.1) * ι (p₁.2 * p₂.2)
        = (s p₁.1 * s p₂.1) * (ι p₁.2 * ι p₂.2) := by rw [hs_mul, hι_mul]
      _ = s p₁.1 * (s p₂.1 * (ι p₁.2 * ι p₂.2)) := mul_assoc _ _ _
      _ = s p₁.1 * ((s p₂.1 * ι p₁.2) * ι p₂.2) := by rw [mul_assoc]
      _ = s p₁.1 * ((ι p₁.2 * s p₂.1) * ι p₂.2) := by rw [hι_cent p₁.2 (s p₂.1)]
      _ = s p₁.1 * (ι p₁.2 * (s p₂.1 * ι p₂.2)) := by rw [mul_assoc]
      _ = (s p₁.1 * ι p₁.2) * (s p₂.1 * ι p₂.2) := (mul_assoc _ _ _).symm
  · intro ⟨g₁, z₁⟩ ⟨g₂, z₂⟩ heq
    have hπ_ι : ∀ z, π (ι z) = 1 := fun z => (hker (ι z)).2 ⟨z, rfl⟩
    have hg : g₁ = g₂ :=
      calc g₁ = g₁ * 1 := (mul_one g₁).symm
        _ = π (s g₁) * π (ι z₁) := by rw [hsec, hπ_ι]
        _ = π (s g₁ * ι z₁) := (hπ_mul _ _).symm
        _ = π (s g₂ * ι z₂) := by rw [heq]
        _ = π (s g₂) * π (ι z₂) := hπ_mul _ _
        _ = g₂ * 1 := by rw [hsec, hπ_ι]
        _ = g₂ := mul_one g₂
    subst hg
    have hιz : ι z₁ = ι z₂ :=
      calc ι z₁ = (s g₁)⁻¹ * (s g₁ * ι z₁) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
        _ = (s g₁)⁻¹ * (s g₁ * ι z₂) := by rw [heq]
        _ = ι z₂ := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    have hz : z₁ = z₂ := hι_inj z₁ z₂ hιz
    subst hz
    rfl
  · intro m
    have hk : π ((s (π m))⁻¹ * m) = 1 := by
      rw [hπ_mul, group_hom_inv π hπ_mul, hsec, inv_mul_cancel]
    rcases (hker _).1 hk with ⟨z, hz⟩
    refine ⟨(π m, z), ?_⟩
    calc s (π m) * ι z = s (π m) * ((s (π m))⁻¹ * m) := by rw [hz]
      _ = (s (π m) * (s (π m))⁻¹) * m := (mul_assoc _ _ _).symm
      _ = 1 * m := by rw [mul_inv_cancel]
      _ = m := one_mul m
  · intro ν detG hν_mul hν_ι hν_s p
    rw [hν_mul, hν_s, hν_ι]

/-! ### Part 2: Explicit Clifford Algebra `Cl(V_4) = M_4(K)` Realization -/

private theorem mat4_ext {K : Type} {A B : Mat4 K}
    (h : ∀ i j : Fin 4, A i j = B i j) : A = B :=
  funext fun i => funext fun j => h i j

private theorem forall_fin4 {P : Fin 4 → Prop}
    (h0 : P ⟨0, by decide⟩) (h1 : P ⟨1, by decide⟩)
    (h2 : P ⟨2, by decide⟩) (h3 : P ⟨3, by decide⟩) : ∀ i : Fin 4, P i := by
  intro ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

private theorem mat2Det_mul {K : Type} [CommRing K] (g₁ g₂ : Mat2 K) :
    mat2Det (mat2Mul g₁ g₂) = mat2Det g₁ * mat2Det g₂ := by
  dsimp only [mat2Det, mat2Mul]
  have h1 : (g₁.a * g₂.a + g₁.b * g₂.c) * (g₁.c * g₂.b + g₁.d * g₂.d) =
      (g₁.a * g₁.c * (g₂.a * g₂.b) + g₁.a * g₁.d * (g₂.a * g₂.d)) +
      (g₁.b * g₁.c * (g₂.c * g₂.b) + g₁.b * g₁.d * (g₂.c * g₂.d)) := by
    rw [right_distrib, left_distrib, left_distrib]
    rw [mul4_rearr g₁.a g₂.a g₁.c g₂.b, mul4_rearr g₁.a g₂.a g₁.d g₂.d,
        mul4_rearr g₁.b g₂.c g₁.c g₂.b, mul4_rearr g₁.b g₂.c g₁.d g₂.d]
  have h2 : (g₁.a * g₂.b + g₁.b * g₂.d) * (g₁.c * g₂.a + g₁.d * g₂.c) =
      (g₁.a * g₁.c * (g₂.a * g₂.b) + g₁.a * g₁.d * (g₂.b * g₂.c)) +
      (g₁.b * g₁.c * (g₂.a * g₂.d) + g₁.b * g₁.d * (g₂.c * g₂.d)) := by
    rw [right_distrib, left_distrib, left_distrib]
    rw [mul4_rearr g₁.a g₂.b g₁.c g₂.a, mul4_rearr g₁.a g₂.b g₁.d g₂.c,
        mul4_rearr g₁.b g₂.d g₁.c g₂.a, mul4_rearr g₁.b g₂.d g₁.d g₂.c]
    rw [mul_comm g₂.b g₂.a, mul_comm g₂.d g₂.a, mul_comm g₂.d g₂.c]
  have h3 : (g₁.a * g₁.d - g₁.b * g₁.c) * (g₂.a * g₂.d - g₂.b * g₂.c) =
      (g₁.a * g₁.d * (g₂.a * g₂.d) + -(g₁.a * g₁.d * (g₂.b * g₂.c))) +
      (-(g₁.b * g₁.c * (g₂.a * g₂.d)) + g₁.b * g₁.c * (g₂.c * g₂.b)) := by
    rw [sub_mul', mul_sub', mul_sub', sub_eq_add_neg, sub_eq_add_neg, sub_eq_add_neg]
    rw [neg_add', neg_neg', mul_comm g₂.b g₂.c]
  rw [h1, h2, h3, sub_eq_add_neg, neg_add', neg_add', neg_add']
  exact cancel_pair _ _ _ _ _ _

private theorem part2a (K : Type) [CommRing K] :
    mat4Mul (cliffE1 (K := K)) cliffE1 = mat4Zero ∧
    mat4Mul (cliffE2 (K := K)) cliffE2 = mat4Zero ∧
    mat4Mul (cliffF1 (K := K)) cliffF1 = mat4Zero ∧
    mat4Mul (cliffF2 (K := K)) cliffF2 = mat4Zero ∧
    mat4Add (mat4Mul (cliffE1 (K := K)) cliffE2) (mat4Mul cliffE2 cliffE1) = mat4Zero ∧
    mat4Add (mat4Mul (cliffF1 (K := K)) cliffF2) (mat4Mul cliffF2 cliffF1) = mat4Zero ∧
    mat4Add (mat4Mul (cliffE1 (K := K)) cliffF1) (mat4Mul cliffF1 cliffE1) = mat4One ∧
    mat4Add (mat4Mul (cliffE2 (K := K)) cliffF2) (mat4Mul cliffF2 cliffE2) = mat4One ∧
    mat4Add (mat4Mul (cliffE1 (K := K)) cliffF2) (mat4Mul cliffF2 cliffE1) = mat4Zero ∧
    mat4Add (mat4Mul (cliffE2 (K := K)) cliffF1) (mat4Mul cliffF1 cliffE2) = mat4Zero := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;>
    (dsimp only [mat4Mul, mat4Zero, cliffE1];
     simp only [zero_mul, mul_zero, add_zero])
  · apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;>
    (dsimp only [mat4Mul, mat4Zero, cliffE2];
     simp only [zero_mul, mul_zero, add_zero])
  · apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;>
    (dsimp only [mat4Mul, mat4Zero, cliffF1];
     simp only [zero_mul, mul_zero, add_zero])
  · apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;>
    (dsimp only [mat4Mul, mat4Zero, cliffF2];
     simp only [zero_mul, mul_zero, add_zero])
  · apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;>
    (dsimp only [mat4Add, mat4Mul, mat4Zero, cliffE1, cliffE2];
     simp only [zero_mul, mul_zero, mul_one, zero_add, add_zero, add_neg_cancel])
  · apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;>
    (dsimp only [mat4Add, mat4Mul, mat4Zero, cliffF1, cliffF2];
     simp only [zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, neg_add_cancel])
  · apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;>
    (dsimp only [mat4Add, mat4Mul, mat4One, cliffE1, cliffF1];
     simp only [zero_mul, mul_zero, one_mul, zero_add, add_zero, ↓reduceIte, Fin.mk.injEq];
     try simp)
  · apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;>
    (dsimp only [mat4Add, mat4Mul, mat4One, cliffE2, cliffF2];
     simp only [zero_mul, mul_zero, one_mul, zero_add, add_zero, neg_mul', mul_neg', neg_neg',
                ↓reduceIte, Fin.mk.injEq];
     try simp)
  · apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;>
    (dsimp only [mat4Add, mat4Mul, mat4Zero, cliffE1, cliffF2];
     simp only [zero_mul, mul_zero, mul_one, zero_add, add_zero, add_neg_cancel])
  · apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;>
    (dsimp only [mat4Add, mat4Mul, mat4Zero, cliffE2, cliffF1];
     simp only [zero_mul, mul_zero, one_mul, mul_one, zero_add, add_zero, add_neg_cancel])

private theorem part2b_one (K : Type) [CommRing K] :
    siegelEmbed (K := K) mat2One 1 = mat4One := by
  apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;>
  (dsimp only [siegelEmbed, evenBlock, mat2One, mat2Det, mat2Smul, mat4One];
   simp only [one_mul, mul_zero, sub_eq_add_neg, neg_zero', add_zero, ↓reduceIte, Fin.mk.injEq];
   try simp)

private theorem part2b_mul (K : Type) [CommRing K] (g₁ g₂ : Mat2 K) (l₁ l₂ : K) :
    mat4Mul (siegelEmbed g₁ l₁) (siegelEmbed g₂ l₂) =
      siegelEmbed (mat2Mul g₁ g₂) (l₁ * l₂) := by
  apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;>
  (dsimp only [mat4Mul, siegelEmbed, evenBlock, mat2Smul, mat2Mul];
   simp only [zero_mul, mul_zero, zero_add, add_zero])
  · rw [left_distrib, mul4_rearr l₁ g₁.a l₂ g₂.a, mul4_rearr l₁ g₁.b l₂ g₂.c]
  · rw [left_distrib, mul4_rearr l₁ g₁.a l₂ g₂.b, mul4_rearr l₁ g₁.b l₂ g₂.d]
  · rw [left_distrib, mul4_rearr l₁ g₁.c l₂ g₂.a, mul4_rearr l₁ g₁.d l₂ g₂.c]
  · rw [left_distrib, mul4_rearr l₁ g₁.c l₂ g₂.b, mul4_rearr l₁ g₁.d l₂ g₂.d]
  · change l₁ * mat2Det g₁ * (l₂ * mat2Det g₂) = l₁ * l₂ * mat2Det (mat2Mul g₁ g₂)
    rw [mat2Det_mul, mul4_rearr l₁ (mat2Det g₁) l₂ (mat2Det g₂)]

private theorem part2b_norm (K : Type) [CommRing K] (g : Mat2 K) (lam : K) :
    mat4Mul (siegelEmbed g lam)
      (evenRev ⟨lam, 0, 0, lam * mat2Det g⟩ (mat2Smul lam g)) =
      mat4Smul (lam * lam * mat2Det g) mat4One := by
  apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;>
  (dsimp only [mat4Mul, siegelEmbed, evenRev, evenBlock, mat2Adj, mat2Smul, mat4Smul, mat4One];
   simp only [zero_mul, mul_zero, zero_add, add_zero, mul_one, mul_neg', ↓reduceIte, Fin.mk.injEq];
   try simp)
  · rw [mul_assoc]
  · rw [mat2Det, mul_sub', mul4_rearr lam g.a lam g.d, mul4_rearr lam g.b lam g.c,
        sub_eq_add_neg]
  · rw [mul4_rearr lam g.a lam g.b, mul4_rearr lam g.b lam g.a,
        mul_comm g.b g.a, neg_add_cancel]
  · rw [mul4_rearr lam g.c lam g.d, mul4_rearr lam g.d lam g.c,
        mul_comm g.d g.c, add_neg_cancel]
  · rw [mat2Det, mul_sub', mul4_rearr lam g.c lam g.b, mul4_rearr lam g.d lam g.a,
        mul_comm g.c g.b, mul_comm g.d g.a, add_comm, sub_eq_add_neg]
  · rw [mul_comm (lam * mat2Det g) lam, mul_assoc]

private theorem part2b_conjE1 (K : Type) [CommRing K] (g : Mat2 K) (lam : K) :
    mat4Mul (siegelEmbed g lam) cliffE1 =
      mat4Mul (mat4Add (mat4Smul g.a cliffE1) (mat4Smul g.c cliffE2)) (siegelEmbed g lam) := by
  apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;>
  (dsimp only [mat4Mul, mat4Add, mat4Smul, siegelEmbed, evenBlock, mat2Smul, cliffE1, cliffE2];
   simp only [zero_mul, mul_zero, mul_one, zero_add, add_zero, mul_neg', neg_mul'])
  · exact mul_comm lam g.a
  · exact mul_comm lam g.c
  · rw [← mul_assoc g.c lam g.a, mul_comm g.c lam, mul_assoc lam g.c g.a,
        ← mul_assoc g.a lam g.c, mul_comm g.a lam, mul_assoc lam g.a g.c,
        mul_comm g.c g.a, neg_add_cancel]
  · rw [mat2Det, mul_sub', sub_eq_add_neg, add_comm]
    rw [← mul_assoc g.a lam g.d, mul_comm g.a lam, mul_assoc lam g.a g.d]
    rw [← mul_assoc g.c lam g.b, mul_comm g.c lam, mul_assoc lam g.c g.b, mul_comm g.c g.b]

private theorem part2b_conjE2 (K : Type) [CommRing K] (g : Mat2 K) (lam : K) :
    mat4Mul (siegelEmbed g lam) cliffE2 =
      mat4Mul (mat4Add (mat4Smul g.b cliffE1) (mat4Smul g.d cliffE2)) (siegelEmbed g lam) := by
  apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;>
  (dsimp only [mat4Mul, mat4Add, mat4Smul, siegelEmbed, evenBlock, mat2Smul, cliffE1, cliffE2];
   simp only [zero_mul, mul_zero, mul_one, zero_add, add_zero, mul_neg', neg_mul', neg_zero'])
  · exact mul_comm lam g.b
  · exact mul_comm lam g.d
  · rw [mat2Det, mul_sub', sub_eq_add_neg, neg_add', neg_neg']
    rw [← mul_assoc g.b lam g.c, mul_comm g.b lam, mul_assoc lam g.b g.c]
    rw [← mul_assoc g.d lam g.a, mul_comm g.d lam, mul_assoc lam g.d g.a, mul_comm g.d g.a]
  · rw [← mul_assoc g.d lam g.b, mul_comm g.d lam, mul_assoc lam g.d g.b,
        ← mul_assoc g.b lam g.d, mul_comm g.b lam, mul_assoc lam g.b g.d,
        mul_comm g.d g.b, neg_add_cancel]

private theorem part2b_conjF1 (K : Type) [CommRing K] (g : Mat2 K) (lam : K) :
    mat4Mul (mat4Smul (mat2Det g) (siegelEmbed g lam)) cliffF1 =
      mat4Mul (mat4Add (mat4Smul g.d cliffF1) (mat4Smul (-g.b) cliffF2)) (siegelEmbed g lam) := by
  apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;>
  (dsimp only [mat4Mul, mat4Add, mat4Smul, siegelEmbed, evenBlock, mat2Smul, cliffF1, cliffF2];
   simp only [zero_mul, mul_zero, mul_one, zero_add, add_zero, mul_neg', neg_mul'])
  · rw [mat2Det, mul_comm (g.a * g.d - g.b * g.c) lam, mul_sub', sub_eq_add_neg]
    rw [← mul_assoc g.d lam g.a, mul_comm g.d lam, mul_assoc lam g.d g.a, mul_comm g.d g.a]
    rw [← mul_assoc g.b lam g.c, mul_comm g.b lam, mul_assoc lam g.b g.c]
  · rw [← mul_assoc g.d lam g.b, mul_comm g.d lam, mul_assoc lam g.d g.b,
        ← mul_assoc g.b lam g.d, mul_comm g.b lam, mul_assoc lam g.b g.d,
        mul_comm g.d g.b, add_neg_cancel]
  · rw [neg_neg', mul_comm g.b (lam * mat2Det g), ← mul_assoc (mat2Det g) lam g.b,
        mul_comm (mat2Det g) lam]
  · rw [mul_comm g.d (lam * mat2Det g), ← mul_assoc (mat2Det g) lam g.d,
        mul_comm (mat2Det g) lam]

private theorem part2b_conjF2 (K : Type) [CommRing K] (g : Mat2 K) (lam : K) :
    mat4Mul (mat4Smul (mat2Det g) (siegelEmbed g lam)) cliffF2 =
      mat4Mul (mat4Add (mat4Smul (-g.c) cliffF1) (mat4Smul g.a cliffF2)) (siegelEmbed g lam) := by
  apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;>
  (dsimp only [mat4Mul, mat4Add, mat4Smul, siegelEmbed, evenBlock, mat2Smul, cliffF1, cliffF2];
   simp only [zero_mul, mul_zero, mul_one, zero_add, add_zero, mul_neg', neg_mul', neg_zero'])
  · rw [← mul_assoc g.c lam g.a, mul_comm g.c lam, mul_assoc lam g.c g.a,
        ← mul_assoc g.a lam g.c, mul_comm g.a lam, mul_assoc lam g.a g.c,
        mul_comm g.c g.a, neg_add_cancel]
  · rw [mat2Det, mul_comm (g.a * g.d - g.b * g.c) lam, mul_sub', sub_eq_add_neg, add_comm]
    rw [← mul_assoc g.c lam g.b, mul_comm g.c lam, mul_assoc lam g.c g.b, mul_comm g.c g.b]
    rw [← mul_assoc g.a lam g.d, mul_comm g.a lam, mul_assoc lam g.a g.d]
  · rw [mul_comm g.a (lam * mat2Det g), ← mul_assoc (mat2Det g) lam g.a,
        mul_comm (mat2Det g) lam]
  · rw [mul_comm g.c (lam * mat2Det g), ← mul_assoc (mat2Det g) lam g.c,
        mul_comm (mat2Det g) lam]

private theorem part2c (K : Type) [CommRing K] :
    ∀ (A B g h : Mat2 K) (lamInv : K),
      A.a * lamInv = 1 →
      mat4Mul (evenBlock A B) cliffE1 =
        mat4Mul (mat4Add (mat4Smul g.a cliffE1) (mat4Smul g.c cliffE2)) (evenBlock A B) →
      mat4Mul (evenBlock A B) cliffE2 =
        mat4Mul (mat4Add (mat4Smul g.b cliffE1) (mat4Smul g.d cliffE2)) (evenBlock A B) →
      mat4Mul (evenBlock A B) cliffF1 =
        mat4Mul (mat4Add (mat4Smul h.a cliffF1) (mat4Smul h.c cliffF2)) (evenBlock A B) →
      evenBlock A B = siegelEmbed g A.a ∧
      (∀ (g' : Mat2 K) (lam' : K),
        siegelEmbed g' lam' = evenBlock A B → lam' = A.a ∧ g' = g) := by
  intro A B g h lamInv hinv hE1 hE2 hF1
  have hAb : A.b = 0 := by
    have h02 := congrFun (congrFun hE1 ⟨0, by decide⟩) ⟨2, by decide⟩
    dsimp only [mat4Mul, mat4Add, mat4Smul, evenBlock, cliffE1, cliffE2] at h02
    simpa only [zero_mul, mul_zero, mul_one, zero_add, add_zero] using h02
  have hAc : A.c = 0 := by
    have h31 := congrFun (congrFun hF1 ⟨3, by decide⟩) ⟨1, by decide⟩
    dsimp only [mat4Mul, mat4Add, mat4Smul, evenBlock, cliffF1, cliffF2] at h31
    simpa only [zero_mul, mul_zero, mul_one, zero_add, add_zero] using h31
  have hBa : B.a = A.a * g.a := by
    have h10 := congrFun (congrFun hE1 ⟨1, by decide⟩) ⟨0, by decide⟩
    dsimp only [mat4Mul, mat4Add, mat4Smul, evenBlock, cliffE1, cliffE2] at h10
    simp only [zero_mul, mul_zero, mul_one, zero_add, add_zero] at h10
    rw [h10, mul_comm]
  have hBc : B.c = A.a * g.c := by
    have h20 := congrFun (congrFun hE1 ⟨2, by decide⟩) ⟨0, by decide⟩
    dsimp only [mat4Mul, mat4Add, mat4Smul, evenBlock, cliffE1, cliffE2] at h20
    simp only [zero_mul, mul_zero, mul_one, zero_add, add_zero] at h20
    rw [h20, mul_comm]
  have hBb : B.b = A.a * g.b := by
    have h10 := congrFun (congrFun hE2 ⟨1, by decide⟩) ⟨0, by decide⟩
    dsimp only [mat4Mul, mat4Add, mat4Smul, evenBlock, cliffE1, cliffE2] at h10
    simp only [zero_mul, mul_zero, mul_one, zero_add, add_zero] at h10
    rw [h10, mul_comm]
  have hBd : B.d = A.a * g.d := by
    have h20 := congrFun (congrFun hE2 ⟨2, by decide⟩) ⟨0, by decide⟩
    dsimp only [mat4Mul, mat4Add, mat4Smul, evenBlock, cliffE1, cliffE2] at h20
    simp only [zero_mul, mul_zero, mul_one, zero_add, add_zero] at h20
    rw [h20, mul_comm]
  have hAd : A.d = A.a * mat2Det g := by
    have h32 := congrFun (congrFun hE1 ⟨3, by decide⟩) ⟨2, by decide⟩
    dsimp only [mat4Mul, mat4Add, mat4Smul, evenBlock, cliffE1, cliffE2] at h32
    simp only [mul_zero, mul_one, zero_add, add_zero, mul_neg', neg_mul'] at h32
    rw [h32, hBb, hBd, mat2Det, mul_sub', sub_eq_add_neg, add_comm]
    rw [← mul_assoc g.a A.a g.d, mul_comm g.a A.a, mul_assoc A.a g.a g.d]
    rw [← mul_assoc g.c A.a g.b, mul_comm g.c A.a, mul_assoc A.a g.c g.b, mul_comm g.c g.b]
  have heq : evenBlock A B = siegelEmbed g A.a := by
    apply mat4_ext; apply forall_fin4 <;> apply forall_fin4 <;>
    (dsimp only [siegelEmbed, evenBlock, mat2Smul];
     simp only [hAb, hAc, hAd, hBa, hBb, hBc, hBd])
  refine ⟨heq, ?_⟩
  intro g' lam' h'
  have h'' : siegelEmbed g' lam' = siegelEmbed g A.a := h'.trans heq
  have hlam : lam' = A.a := by
    have h00 := congrFun (congrFun h'' ⟨0, by decide⟩) ⟨0, by decide⟩
    dsimp only [siegelEmbed, evenBlock] at h00
    exact h00
  subst hlam
  have hga : g'.a = g.a := by
    have h11 := congrFun (congrFun h'' ⟨1, by decide⟩) ⟨1, by decide⟩
    dsimp only [siegelEmbed, evenBlock, mat2Smul] at h11
    exact mul_left_cancel_of_inv hinv h11
  have hgb : g'.b = g.b := by
    have h12 := congrFun (congrFun h'' ⟨1, by decide⟩) ⟨2, by decide⟩
    dsimp only [siegelEmbed, evenBlock, mat2Smul] at h12
    exact mul_left_cancel_of_inv hinv h12
  have hgc : g'.c = g.c := by
    have h21 := congrFun (congrFun h'' ⟨2, by decide⟩) ⟨1, by decide⟩
    dsimp only [siegelEmbed, evenBlock, mat2Smul] at h21
    exact mul_left_cancel_of_inv hinv h21
  have hgd : g'.d = g.d := by
    have h22 := congrFun (congrFun h'' ⟨2, by decide⟩) ⟨2, by decide⟩
    dsimp only [siegelEmbed, evenBlock, mat2Smul] at h22
    exact mul_left_cancel_of_inv hinv h22
  refine ⟨rfl, ?_⟩
  cases g'; cases g
  dsimp only at hga hgb hgc hgd
  subst hga; subst hgb; subst hgc; subst hgd
  rfl

/-! ### Part 2d: Irrationality of `√2` (no lift of `diag(2, 1)` to `Spin_4(Q)`) -/

private theorem even_of_sq_even (x : Int) (h : (x * x) % 2 = 0) : x % 2 = 0 := by
  have hmul : (x * x) % 2 = ((x % 2) * (x % 2)) % 2 := Int.mul_emod x x 2
  have hsplit : x % 2 = 0 ∨ x % 2 = 1 := by omega
  rcases hsplit with h0 | h1
  · exact h0
  · rw [h1] at hmul
    omega

private theorem two_mul_sq_int (k : Int) : (2 * k) * (2 * k) = 4 * (k * k) :=
  calc (2 * k) * (2 * k) = 2 * (k * (2 * k)) := Int.mul_assoc 2 k (2 * k)
    _ = 2 * ((k * 2) * k) := by rw [Int.mul_assoc k 2 k]
    _ = 2 * ((2 * k) * k) := by rw [Int.mul_comm k 2]
    _ = 2 * (2 * (k * k)) := by rw [Int.mul_assoc 2 k k]
    _ = (2 * 2) * (k * k) := (Int.mul_assoc 2 2 (k * k)).symm
    _ = 4 * (k * k) := rfl

private theorem two_mul_sq_ne_sq_aux :
    ∀ (n : Nat) (p q : Int), q.natAbs = n → q ≠ 0 → 2 * (p * p) ≠ q * q := by
  intro n
  refine Nat.strongRecOn n ?_
  intro n ih p q hqn hq hEq
  have hq_even : q % 2 = 0 := even_of_sq_even q (by omega)
  let q' : Int := q / 2
  have hq_eq : q = 2 * q' := by omega
  have hq'_ne : q' ≠ 0 := by omega
  have hp2 : p * p = 2 * (q' * q') := by
    have h1 : q * q = 4 * (q' * q') := by rw [hq_eq, two_mul_sq_int]
    omega
  have hp_even : p % 2 = 0 := even_of_sq_even p (by omega)
  let p' : Int := p / 2
  have hp_eq : p = 2 * p' := by omega
  have hstep : 2 * (p' * p') = q' * q' := by
    have h1 : p * p = 4 * (p' * p') := by rw [hp_eq, two_mul_sq_int]
    omega
  have hlt : q'.natAbs < n := by omega
  exact ih q'.natAbs hlt p' q' rfl hq'_ne hstep

/-! ### Part 3: Non-Uniqueness of the Siegel Parabolic in Even Rank -/

private theorem part3 :
    ∀ (K : Type) [CommRing K], (1 : K) ≠ 0 →
      ∀ (A B Ainv Binv : Mat2 K),
        mat4Mul (evenBlock A B) (evenBlock Ainv Binv) = mat4One →
        ¬ ∃ (c : K),
          mat4Mul (mat4Mul (evenBlock A B) (mat4Mul cliffE1 cliffE2)) (evenBlock Ainv Binv) =
            mat4Smul c (mat4Mul cliffE1 cliffF2) ∧ c ≠ 0 := by
  intro K _ _ A B Ainv Binv _ ⟨c, hconj, hc⟩
  have h12 := congrFun (congrFun hconj ⟨1, by decide⟩) ⟨2, by decide⟩
  dsimp only [mat4Mul, mat4Smul, evenBlock, cliffE1, cliffE2, cliffF2] at h12
  simp only [zero_mul, mul_zero, mul_one, zero_add, add_zero] at h12
  exact hc h12.symm

/-! ### Part 4: General-Rank Maximal Torus Splitting -/

private theorem prodSelected_mul {K : Type} [CommRing K] :
    ∀ (n : Nat) (t₁ t₂ : Fin n → K) (s : Fin n → Bool),
      prodSelected n t₁ s * prodSelected n t₂ s =
        prodSelected n (fun i => t₁ i * t₂ i) s
  | 0, _, _, _ => one_mul 1
  | n + 1, t₁, t₂, s => by
      dsimp only [prodSelected]
      rw [mul4_rearr, prodSelected_mul n]
      cases s ⟨n, Nat.lt_succ_self n⟩ <;> simp

private theorem prodSelected_mul_not {K : Type} [CommRing K] :
    ∀ (n : Nat) (t : Fin n → K) (s : Fin n → Bool),
      prodSelected n t s * prodSelected n t (fun i => !s i) = prodAll n t
  | 0, _, _ => one_mul 1
  | n + 1, t, s => by
      dsimp only [prodSelected, prodAll]
      rw [mul4_rearr, prodSelected_mul_not n]
      by_cases hs : s ⟨n, Nat.lt_succ_self n⟩ = true
      · simp [hs, mul_one]
      · have hsf : s ⟨n, Nat.lt_succ_self n⟩ = false := by
          cases h : s ⟨n, Nat.lt_succ_self n⟩
          · rfl
          · exact absurd h hs
        simp [hsf, one_mul]

private theorem prodSelected_false {K : Type} [CommRing K] :
    ∀ (n : Nat) (t : Fin n → K),
      prodSelected n t (fun _ => false) = 1
  | 0, _ => rfl
  | n + 1, t => by
      dsimp only [prodSelected]
      rw [prodSelected_false n]
      simp

private theorem prodSelected_singleton {K : Type} [CommRing K] :
    ∀ (n : Nat) (t : Fin n → K) (i : Fin n),
      prodSelected n t (fun j => decide (j = i)) = t i
  | 0, _, i => nomatch i
  | n + 1, t, i => by
      dsimp only [prodSelected]
      by_cases h : i.val = n
      · have hi : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) = i := Fin.ext h.symm
        have hfalse : (fun j : Fin n => decide ((⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = i)) =
            (fun _ => false) := by
          funext j
          have hne : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) ≠ i := by
            intro heq
            have : j.val = i.val := congrArg Fin.val heq
            omega
          simp [hne]
        rw [hfalse, prodSelected_false, hi]
        simp [one_mul]
      · have hlt : i.val < n := by omega
        have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ i := by
          intro heq
          have : n = i.val := congrArg Fin.val heq
          exact h this.symm
        have hpred : (fun j : Fin n => decide ((⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = i)) =
            (fun j : Fin n => decide (j = ⟨i.val, hlt⟩)) := by
          funext j
          by_cases hj : j.val = i.val
          · have h1 : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) = i := Fin.ext hj
            have h2 : j = ⟨i.val, hlt⟩ := Fin.ext hj
            rw [decide_eq_true h1, decide_eq_true h2]
          · have h2 : j ≠ ⟨i.val, hlt⟩ :=
              fun heq => hj (congrArg Fin.val heq)
            have h1 : (⟨j.val, Nat.lt_succ_of_lt j.isLt⟩ : Fin (n + 1)) ≠ i :=
              fun heq => hj (congrArg Fin.val heq)
            rw [decide_eq_false h1, decide_eq_false h2]
        rw [hpred, prodSelected_singleton n (fun j => t ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩) ⟨i.val, hlt⟩]
        simp [hne, mul_one]

private theorem part4 :
    ∀ (K : Type) [CommRing K] (n : Nat),
      (∀ (t₁ t₂ : Fin n → K) (l₁ l₂ : K) (s : Fin n → Bool),
        torusEmbed n t₁ l₁ s * torusEmbed n t₂ l₂ s =
          torusEmbed n (fun i => t₁ i * t₂ i) (l₁ * l₂) s) ∧
      (∀ (t : Fin n → K) (lam : K) (s : Fin n → Bool),
        torusEmbed n t lam s * torusEmbed n t lam (fun i => !s i) =
          lam * lam * prodAll n t) ∧
      (∀ (t₁ t₂ : Fin n → K) (l₁ l₂ l₁Inv : K),
        l₁ * l₁Inv = 1 →
        torusEmbed n t₁ l₁ = torusEmbed n t₂ l₂ →
        l₁ = l₂ ∧ t₁ = t₂) := by
  intro K _ n
  refine ⟨?_, ?_, ?_⟩
  · intro t₁ t₂ l₁ l₂ s
    dsimp only [torusEmbed]
    rw [mul4_rearr, prodSelected_mul]
  · intro t lam s
    dsimp only [torusEmbed]
    rw [mul4_rearr, prodSelected_mul_not]
  · intro t₁ t₂ l₁ l₂ l₁Inv hinv heq
    have hl : l₁ = l₂ := by
      have h0 := congrFun heq (fun _ => false)
      simp only [torusEmbed, prodSelected_false, mul_one] at h0
      exact h0
    refine ⟨hl, ?_⟩
    funext i
    have hi := congrFun heq (fun j => decide (j = i))
    simp only [torusEmbed, prodSelected_singleton, hl] at hi
    rw [← hl] at hi
    exact mul_left_cancel_of_inv hinv hi

end OMA.S_mo_324831

theorem OMA.solution : type_of% @OMA.S_mo_324831.main := by
  refine ⟨OMA.S_mo_324831.part1, ?_, ?_, OMA.S_mo_324831.part3, OMA.S_mo_324831.part4⟩
  · intro K _
    refine ⟨OMA.S_mo_324831.part2a K, ?_, OMA.S_mo_324831.part2c K⟩
    exact ⟨OMA.S_mo_324831.part2b_one K, OMA.S_mo_324831.part2b_mul K,
           OMA.S_mo_324831.part2b_norm K, fun g lam =>
             ⟨OMA.S_mo_324831.part2b_conjE1 K g lam, OMA.S_mo_324831.part2b_conjE2 K g lam,
              OMA.S_mo_324831.part2b_conjF1 K g lam, OMA.S_mo_324831.part2b_conjF2 K g lam⟩⟩
  · intro p q hq
    exact OMA.S_mo_324831.two_mul_sq_ne_sq_aux q.natAbs p q rfl hq
