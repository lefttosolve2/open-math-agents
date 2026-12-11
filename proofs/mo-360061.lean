import OMAStatements.S_mo_360061

namespace OMA.S_mo_360061

/-! ## Part 1 Proof: Normalization and Arithmetic Genus 1 Classification -/

private lemma natSum_ge_of_mem : ∀ (m : Nat) (δ : Fin m → Nat) (i : Fin m), δ i ≤ natSum m δ
  | 0, _, i => Fin.elim0 i
  | m + 1, δ, ⟨k, hk⟩ => by
      dsimp only [natSum]
      by_cases hlt : k < m
      · have ih := natSum_ge_of_mem m (fun j => δ ⟨j.1, Nat.lt_succ_of_lt j.2⟩) ⟨k, hlt⟩
        dsimp only at ih
        omega
      · have hkm : k = m := by omega
        subst hkm
        omega

private lemma natSum_eq_self_imp_zero :
    ∀ (m : Nat) (δ : Fin m → Nat) (i₀ : Fin m),
      natSum m δ = δ i₀ → ∀ i : Fin m, i ≠ i₀ → δ i = 0
  | 0, _, i₀, _, _, _ => Fin.elim0 i₀
  | m + 1, δ, ⟨k₀, hk₀⟩, hsum, ⟨k, hk⟩, hne => by
      dsimp only [natSum] at hsum
      let δ' : Fin m → Nat := fun j => δ ⟨j.1, Nat.lt_succ_of_lt j.2⟩
      have hsum_eq : natSum m δ' + δ ⟨m, Nat.lt_succ_self m⟩ = δ ⟨k₀, hk₀⟩ := hsum
      by_cases hlt0 : k₀ < m
      · have hge := natSum_ge_of_mem m δ' ⟨k₀, hlt0⟩
        have hge' : δ ⟨k₀, hk₀⟩ ≤ natSum m δ' := hge
        have hlast : δ ⟨m, Nat.lt_succ_self m⟩ = 0 := by omega
        have hsum' : natSum m δ' = δ' ⟨k₀, hlt0⟩ := by dsimp only [δ']; omega
        by_cases hlt : k < m
        · have hne' : (⟨k, hlt⟩ : Fin m) ≠ ⟨k₀, hlt0⟩ := by
            intro heq
            apply hne
            cases heq
            rfl
          exact natSum_eq_self_imp_zero m δ' ⟨k₀, hlt0⟩ hsum' ⟨k, hlt⟩ hne'
        · have hkm : k = m := by omega
          subst hkm
          exact hlast
      · have hkm0 : k₀ = m := by omega
        subst k₀
        have hsum0 : natSum m δ' = 0 := by omega
        have hlt : k < m := by
          by_contra hge
          apply hne
          have hkm : k = m := by omega
          subst hkm
          rfl
        have hle : δ ⟨k, hk⟩ ≤ natSum m δ' := natSum_ge_of_mem m δ' ⟨k, hlt⟩
        omega

private theorem part1_proof : Part1 := by
  intro g m δ hpa ⟨i₀, hδ₀⟩
  have hle := natSum_ge_of_mem m δ i₀
  have hg : g = 0 := by omega
  have h1 : δ i₀ = 1 := by omega
  have hsum : natSum m δ = δ i₀ := by omega
  exact ⟨hg, i₀, h1, natSum_eq_self_imp_zero m δ i₀ hsum⟩

/-! ## Part 2 Proof: Generalized Riemann--Roch and Cohomological Criterion -/

private theorem part2_proof : Part2 := by
  intro C hpa
  have hrr := C.riemann_roch
  have hvan := C.h1_vanish
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d hd
    have hv : C.h1 (d : Int) = 0 := hvan (d : Int) (by omega)
    have hr := hrr (d : Int)
    omega
  · have hv : C.h1 3 = 0 := hvan 3 (by omega)
    have hr := hrr 3
    omega
  · intro h0_IZ h1_IZ im_dim hchi hex
    have hv3 : C.h1 3 = 0 := hvan 3 (by omega)
    have hr3 := hrr 3
    omega
  · intro d_Z hdZ
    subst hdZ
    have hv : C.h1 (3 - 2) = 0 := hvan (3 - 2) (by omega)
    have hr := hrr (3 - 2)
    omega

/-! ## Polynomial Infrastructure Lemmas -/

private def polyZero {k : Type} [Zero k] : Poly k := fun _ => 0

private def polySingle {k : Type} [Zero k] (m : Nat) (c : k) : Poly k :=
  fun n => if n = m then c else 0

private def polySub {k : Type} [Sub k] (f g : Poly k) : Poly k :=
  fun n => f n - g n

private def polyTrunc {k : Type} [Zero k] (d : Nat) (f : Poly k) : Poly k :=
  fun n => if n ≤ d then f n else 0

private lemma finSum_congr {k : Type} [Add k] [Zero k] :
    ∀ (n : Nat) (a b : Nat → k), (∀ i, i ≤ n → a i = b i) → finSum n a = finSum n b
  | 0, a, b, h => h 0 (Nat.le_refl 0)
  | n + 1, a, b, h => by
      dsimp only [finSum]
      rw [finSum_congr n a b (fun i hi => h i (Nat.le_succ_of_le hi)), h (n + 1) (Nat.le_refl _)]

private lemma finSum_zero {k : Type} [CommRing k] :
    ∀ (n : Nat) (a : Nat → k), (∀ i, i ≤ n → a i = 0) → finSum n a = 0
  | 0, a, h => h 0 (Nat.le_refl 0)
  | n + 1, a, h => by
      dsimp only [finSum]
      rw [finSum_zero n a (fun i hi => h i (Nat.le_succ_of_le hi)), h (n + 1) (Nat.le_refl _), add_zero]

private lemma finSum_add {k : Type} [CommRing k] :
    ∀ (n : Nat) (a b : Nat → k),
      finSum n (fun i => a i + b i) = finSum n a + finSum n b
  | 0, _, _ => rfl
  | n + 1, a, b => by
      dsimp only [finSum]
      rw [finSum_add n a b]
      ring

private lemma finSum_mul_left {k : Type} [CommRing k] (c : k) :
    ∀ (n : Nat) (a : Nat → k),
      finSum n (fun i => c * a i) = c * finSum n a
  | 0, _ => rfl
  | n + 1, a => by
      dsimp only [finSum]
      rw [finSum_mul_left c n a]
      ring

private lemma finSum_single {k : Type} [CommRing k] (j : Nat) (v : k) :
    ∀ (n : Nat) (a : Nat → k),
      (∀ i, i ≤ n → a i = if i = j then v else 0) →
      finSum n a = if j ≤ n then v else 0
  | 0, a, h => by
      dsimp only [finSum]
      rw [h 0 (Nat.le_refl 0)]
      by_cases hj : j = 0
      · subst hj; simp
      · have hne : (0 : Nat) ≠ j := fun e => hj e.symm
        have hnot : ¬ (j ≤ 0) := by omega
        simp [hne, hnot]
  | n + 1, a, h => by
      dsimp only [finSum]
      rw [finSum_single j v n a (fun i hi => h i (Nat.le_succ_of_le hi)), h (n + 1) (Nat.le_refl _)]
      by_cases h1 : n + 1 = j
      · subst h1
        have hnot : ¬ (n + 1 ≤ n) := by omega
        simp [hnot]
      · by_cases h2 : j ≤ n
        · have h3 : j ≤ n + 1 := Nat.le_succ_of_le h2
          simp [h1, h2, h3]
        · have h3 : ¬ (j ≤ n + 1) := by omega
          simp [h1, h2, h3]

private lemma finSum_extend {k : Type} [CommRing k] :
    ∀ (d n : Nat) (a : Nat → k), d ≤ n → (∀ i, d < i → a i = 0) →
      finSum n a = finSum d a
  | d, n, a, hdn, hzero => by
      induction n with
      | zero =>
        have hd0 : d = 0 := by omega
        subst hd0; rfl
      | succ n ih =>
        by_cases heq : d = n + 1
        · subst heq; rfl
        · have hle : d ≤ n := by omega
          dsimp only [finSum]
          rw [ih hle, hzero (n + 1) (by omega), add_zero]

private lemma finSum_succ_shift {k : Type} [CommRing k] :
    ∀ (n : Nat) (a : Nat → k),
      finSum (n + 1) a = a 0 + finSum n (fun i => a (i + 1))
  | 0, _ => rfl
  | n + 1, a => by
      rw [show finSum (n + 1 + 1) a = finSum (n + 1) a + a (n + 1 + 1) from rfl]
      rw [finSum_succ_shift n a]
      dsimp only [finSum]
      ring

private lemma polyAdd_zero_right {k : Type} [CommRing k] (f : Poly k) :
    polyAdd f polyZero = f := by
  funext n; dsimp only [polyAdd, polyZero]; ring

private lemma polyAdd_zero_left {k : Type} [CommRing k] (f : Poly k) :
    polyAdd polyZero f = f := by
  funext n; dsimp only [polyAdd, polyZero]; ring

private lemma polySmul_zero_scalar {k : Type} [CommRing k] (f : Poly k) :
    polySmul (0 : k) f = polyZero := by
  funext n; dsimp only [polySmul, polyZero]; ring

private lemma polySmul_add_scalar {k : Type} [CommRing k] (c₁ c₂ : k) (f : Poly k) :
    polySmul (c₁ + c₂) f = polyAdd (polySmul c₁ f) (polySmul c₂ f) := by
  funext n; dsimp only [polySmul, polyAdd]; ring

private lemma polySub_eq_add_neg {k : Type} [CommRing k] (f g : Poly k) :
    polySub f g = polyAdd f (polySmul (-1 : k) g) := by
  funext n; dsimp only [polySub, polyAdd, polySmul]; ring

private lemma polyMul_add_left {k : Type} [CommRing k] (f₁ f₂ g : Poly k) :
    polyMul (polyAdd f₁ f₂) g = polyAdd (polyMul f₁ g) (polyMul f₂ g) := by
  funext n
  dsimp only [polyMul, polyAdd]
  rw [← finSum_add]
  apply finSum_congr
  intro i _
  ring

private lemma polyMul_add_right {k : Type} [CommRing k] (f g₁ g₂ : Poly k) :
    polyMul f (polyAdd g₁ g₂) = polyAdd (polyMul f g₁) (polyMul f g₂) := by
  funext n
  dsimp only [polyMul, polyAdd]
  rw [← finSum_add]
  apply finSum_congr
  intro i _
  ring

private lemma polyMul_smul_right {k : Type} [CommRing k] (c : k) (f g : Poly k) :
    polyMul f (polySmul c g) = polySmul c (polyMul f g) := by
  funext n
  dsimp only [polyMul, polySmul]
  rw [← finSum_mul_left]
  apply finSum_congr
  intro i _
  ring

private lemma polyMul_zero_right {k : Type} [CommRing k] (f : Poly k) :
    polyMul f polyZero = polyZero := by
  funext n
  dsimp only [polyMul, polyZero]
  apply finSum_zero
  intro i _
  ring

private lemma polyMul_single_left {k : Type} [CommRing k] (m : Nat) (c : k) (g : Poly k) (n : Nat) :
    polyMul (polySingle m c) g n = if m ≤ n then c * g (n - m) else 0 := by
  dsimp only [polyMul]
  apply finSum_single m (c * g (n - m)) n
  intro i _
  dsimp only [polySingle]
  by_cases hi : i = m
  · subst hi; simp
  · simp [hi]

private lemma polyMul_single_single {k : Type} [CommRing k] (m₁ m₂ : Nat) (c₁ c₂ : k) :
    polyMul (polySingle m₁ c₁) (polySingle m₂ c₂) = polySingle (m₁ + m₂) (c₁ * c₂) := by
  funext n
  rw [polyMul_single_left]
  dsimp only [polySingle]
  by_cases h : n = m₁ + m₂
  · subst h
    have hle : m₁ ≤ m₁ + m₂ := Nat.le_add_right m₁ m₂
    have hsub : m₁ + m₂ - m₁ = m₂ := Nat.add_sub_cancel_left m₁ m₂
    simp [hle, hsub]
  · by_cases hle : m₁ ≤ n
    · have hne : n - m₁ ≠ m₂ := by omega
      simp [h, hle, hne]
    · simp [h, hle]

private lemma polyMul_degLe {k : Type} [CommRing k] {d₁ d₂ : Nat} {f g : Poly k}
    (hf : DegLe d₁ f) (hg : DegLe d₂ g) : DegLe (d₁ + d₂) (polyMul f g) := by
  intro n hn
  dsimp only [polyMul]
  apply finSum_zero
  intro i _
  by_cases hi : d₁ < i
  · rw [hf i hi, zero_mul]
  · have h2 : d₂ < n - i := by omega
    rw [hg (n - i) h2, mul_zero]

private lemma polyMul_top {k : Type} [CommRing k] {d₁ d₂ : Nat} {f g : Poly k}
    (hf : DegLe d₁ f) (hg : DegLe d₂ g) :
    polyMul f g (d₁ + d₂) = f d₁ * g d₂ := by
  dsimp only [polyMul]
  have h := finSum_single d₁ (f d₁ * g d₂) (d₁ + d₂) (fun i => f i * g (d₁ + d₂ - i)) (by
    intro i _
    by_cases hi : i = d₁
    · subst i
      have hsub : d₁ + d₂ - d₁ = d₂ := Nat.add_sub_cancel_left d₁ d₂
      simp [hsub]
    · simp only [hi, ite_false]
      by_cases hgt : d₁ < i
      · rw [hf i hgt, zero_mul]
      · have hgt2 : d₂ < d₁ + d₂ - i := by omega
        rw [hg (d₁ + d₂ - i) hgt2, mul_zero])
  rw [h]
  have hle : d₁ ≤ d₁ + d₂ := Nat.le_add_right d₁ d₂
  simp [hle]

private lemma polyEval_add {k : Type} [CommRing k] (d : Nat) (f g : Poly k) (t : k) :
    polyEval d (polyAdd f g) t = polyEval d f t + polyEval d g t := by
  dsimp only [polyEval, polyAdd]
  rw [← finSum_add]
  apply finSum_congr
  intro i _
  ring

private lemma polyEval_smul {k : Type} [CommRing k] (d : Nat) (c : k) (f : Poly k) (t : k) :
    polyEval d (polySmul c f) t = c * polyEval d f t := by
  dsimp only [polyEval, polySmul]
  rw [← finSum_mul_left]
  apply finSum_congr
  intro i _
  ring

private lemma polyEval_extend {k : Type} [CommRing k] {d d' : Nat} {f : Poly k}
    (hf : DegLe d f) (h : d ≤ d') (t : k) :
    polyEval d' f t = polyEval d f t := by
  dsimp only [polyEval]
  apply finSum_extend d d' _ h
  intro i hi
  rw [hf i hi, zero_mul]

private lemma polyEval_single_mul {k : Type} [CommRing k] (m : Nat) (c : k) (g : Poly k) (t : k) :
    ∀ d₂ : Nat, polyEval (m + d₂) (polyMul (polySingle m c) g) t =
      (c * t ^ m) * polyEval d₂ g t
  | 0 => by
      dsimp only [polyEval, finSum]
      have h := finSum_single m (c * g 0 * t ^ m) (m + 0)
        (fun i => polyMul (polySingle m c) g i * t ^ i) (by
          intro i hi
          rw [polyMul_single_left]
          by_cases him : i = m
          · subst him; simp
          · have hnot : ¬ (m ≤ i) := by omega
            simp [him, hnot])
      rw [h]
      simp only [Nat.add_zero, Nat.le_refl, ite_true]
      ring
  | d₂ + 1 => by
      have ih := polyEval_single_mul m c g t d₂
      dsimp only [polyEval] at ih ⊢
      have hstep : m + (d₂ + 1) = (m + d₂) + 1 := by omega
      rw [hstep]
      dsimp only [finSum]
      rw [ih, polyMul_single_left]
      have hle : m ≤ m + d₂ + 1 := by omega
      have hsub : m + d₂ + 1 - m = d₂ + 1 := by omega
      rw [if_pos hle, hsub, show m + d₂ + 1 = m + (d₂ + 1) by omega, pow_add]
      ring

private lemma polyEval_mul {k : Type} [CommRing k] :
    ∀ (d₁ d₂ : Nat) (f g : Poly k) (t : k),
      DegLe d₁ f → DegLe d₂ g →
      polyEval (d₁ + d₂) (polyMul f g) t = polyEval d₁ f t * polyEval d₂ g t
  | 0, d₂, f, g, t, hf, _ => by
      have hf' : f = polySingle 0 (f 0) := by
        funext n
        dsimp only [polySingle]
        by_cases hn : n = 0
        · subst hn; simp
        · simp [hn, hf n (by omega)]
      rw [hf', polyEval_single_mul 0 (f 0) g t d₂]
      dsimp only [polyEval, finSum, polySingle]
      simp
  | d₁ + 1, d₂, f, g, t, hf, hg => by
      let f₀ : Poly k := polyTrunc d₁ f
      have hf₀ : DegLe d₁ f₀ := by
        intro n hn
        dsimp only [f₀, polyTrunc]
        have hnot : ¬ (n ≤ d₁) := by omega
        simp [hnot]
      have hsplit : f = polyAdd f₀ (polySingle (d₁ + 1) (f (d₁ + 1))) := by
        funext n
        dsimp only [polyAdd, f₀, polyTrunc, polySingle]
        by_cases h1 : n ≤ d₁
        · have hne : n ≠ d₁ + 1 := by omega
          simp [h1, hne]
        · by_cases h2 : n = d₁ + 1
          · subst h2; simp [h1]
          · have hgt : d₁ + 1 < n := by omega
            simp [h1, h2, hf n hgt]
      rw [hsplit, polyMul_add_left, polyEval_add, polyEval_add]
      have hdeg0 : DegLe (d₁ + d₂) (polyMul f₀ g) := polyMul_degLe hf₀ hg
      rw [polyEval_extend hdeg0 (by omega : d₁ + d₂ ≤ d₁ + 1 + d₂)]
      rw [polyEval_mul d₁ d₂ f₀ g t hf₀ hg]
      rw [polyEval_single_mul (d₁ + 1) (f (d₁ + 1)) g t d₂]
      rw [polyEval_extend hf₀ (Nat.le_succ d₁)]
      have hsingle : polyEval (d₁ + 1) (polySingle (d₁ + 1) (f (d₁ + 1))) t =
          f (d₁ + 1) * t ^ (d₁ + 1) := by
        dsimp only [polyEval]
        rw [finSum_single (d₁ + 1) (f (d₁ + 1) * t ^ (d₁ + 1)) (d₁ + 1)]
        · simp
        · intro i _
          dsimp only [polySingle]
          by_cases hi : i = d₁ + 1
          · subst hi; simp
          · simp [hi]
      rw [hsingle]
      ring

private lemma polyDeriv_degLe {k : Type} [CommRing k] {d : Nat} {f : Poly k}
    (hf : DegLe d f) : DegLe d (polyDeriv f) := by
  intro n hn
  dsimp only [polyDeriv]
  rw [hf (n + 1) (by omega), mul_zero]

private lemma polyDeriv_mul {k : Type} [CommRing k] (f g : Poly k) :
    polyDeriv (polyMul f g) = polyAdd (polyMul (polyDeriv f) g) (polyMul f (polyDeriv g)) := by
  funext n
  dsimp only [polyDeriv, polyMul, polyAdd]
  have h1 : finSum (n + 1) (fun i => (i : k) * (f i * g (n + 1 - i))) =
      finSum n (fun i => ((i + 1 : Nat) : k) * f (i + 1) * g (n - i)) := by
    rw [finSum_succ_shift]
    simp only [Nat.cast_zero, zero_mul, zero_add]
    apply finSum_congr
    intro i _
    have hsub : n + 1 - (i + 1) = n - i := by omega
    rw [hsub]
    ring
  have h2 : finSum (n + 1) (fun i => ((n + 1 - i : Nat) : k) * (f i * g (n + 1 - i))) =
      finSum n (fun i => f i * (((n - i + 1 : Nat) : k) * g (n - i + 1))) := by
    dsimp only [finSum]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
    apply finSum_congr
    intro i hi
    have hsub : n + 1 - i = n - i + 1 := by omega
    rw [hsub]
    ring
  rw [← h1, ← h2, ← finSum_add, ← finSum_mul_left]
  apply finSum_congr
  intro i hi
  have hsum : (i : k) + ((n + 1 - i : Nat) : k) = ((n + 1 : Nat) : k) := by
    rw [← Nat.cast_add, show i + (n + 1 - i) = n + 1 by omega]
  calc
    ((n + 1 : Nat) : k) * (f i * g (n + 1 - i))
        = ((i : k) + ((n + 1 - i : Nat) : k)) * (f i * g (n + 1 - i)) := by rw [hsum]
    _ = (i : k) * (f i * g (n + 1 - i)) + ((n + 1 - i : Nat) : k) * (f i * g (n + 1 - i)) := by
          ring

private lemma polyEval_deriv_mul {k : Type} [CommRing k]
    {d₁ d₂ : Nat} {f g : Poly k} (hf : DegLe d₁ f) (hg : DegLe d₂ g) (t : k) :
    polyEval (d₁ + d₂) (polyDeriv (polyMul f g)) t =
      polyEval d₁ (polyDeriv f) t * polyEval d₂ g t +
      polyEval d₁ f t * polyEval d₂ (polyDeriv g) t := by
  rw [polyDeriv_mul, polyEval_add]
  rw [polyEval_mul d₁ d₂ (polyDeriv f) g t (polyDeriv_degLe hf) hg]
  rw [polyEval_mul d₁ d₂ f (polyDeriv g) t hf (polyDeriv_degLe hg)]

private lemma polyComp_congr {k : Type} [CommRing k] :
    ∀ (d : Nat) (P₁ P₂ u : Poly k),
      (∀ i, i ≤ d → P₁ i = P₂ i) → polyComp d P₁ u = polyComp d P₂ u
  | 0, P₁, P₂, _, h => by
      dsimp only [polyComp]
      rw [h 0 (Nat.le_refl 0)]
  | d + 1, P₁, P₂, u, h => by
      dsimp only [polyComp]
      rw [polyComp_congr d P₁ P₂ u (fun i hi => h i (Nat.le_succ_of_le hi)), h (d + 1) (Nat.le_refl _)]

private lemma polyComp_add {k : Type} [CommRing k] :
    ∀ (d : Nat) (P₁ P₂ u : Poly k),
      polyComp d (polyAdd P₁ P₂) u = polyAdd (polyComp d P₁ u) (polyComp d P₂ u)
  | 0, P₁, P₂, _ => by
      funext n
      dsimp only [polyComp, polyAdd, polyConst]
      by_cases hn : n = 0 <;> simp [hn]
  | d + 1, P₁, P₂, u => by
      dsimp only [polyComp, polyAdd]
      rw [polyComp_add d P₁ P₂ u, polySmul_add_scalar]
      funext n; dsimp only [polyAdd]; ring

private lemma polyComp_smul {k : Type} [CommRing k] :
    ∀ (d : Nat) (c : k) (P u : Poly k),
      polyComp d (polySmul c P) u = polySmul c (polyComp d P u)
  | 0, c, P, _ => by
      funext n
      dsimp only [polyComp, polySmul, polyConst]
      by_cases hn : n = 0 <;> simp [hn]
  | d + 1, c, P, u => by
      dsimp only [polyComp]
      rw [polyComp_smul d c P u]
      funext n
      dsimp only [polyAdd, polySmul]
      ring

private lemma polyComp_zero {k : Type} [CommRing k] :
    ∀ (d : Nat) (u : Poly k), polyComp d polyZero u = polyZero
  | 0, _ => by
      funext n
      dsimp only [polyComp, polyConst, polyZero]
      by_cases hn : n = 0 <;> simp [hn]
  | d + 1, u => by
      dsimp only [polyComp, polyZero]
      rw [polyComp_zero d u, polySmul_zero_scalar, polyAdd_zero_right]

private lemma polyComp_extend {k : Type} [CommRing k] :
    ∀ (d d' : Nat) (P u : Poly k), d ≤ d' → DegLe d P →
      polyComp d' P u = polyComp d P u
  | d, d', P, u, hle, hdeg => by
      induction d' with
      | zero =>
        have hd0 : d = 0 := by omega
        subst hd0; rfl
      | succ d' ih =>
        by_cases heq : d = d' + 1
        · subst heq; rfl
        · dsimp only [polyComp]
          rw [ih (by omega), hdeg (d' + 1) (by omega), polySmul_zero_scalar, polyAdd_zero_right]

private lemma polyComp_single {k : Type} [CommRing k] :
    ∀ (d m : Nat) (c : k) (u : Poly k),
      m ≤ d → polyComp d (polySingle m c) u = polySmul c (polyPow u m)
  | 0, m, c, u, hmd => by
      have hm0 : m = 0 := by omega
      subst hm0
      funext n
      dsimp only [polyComp, polySingle, polyConst, polySmul, polyPow]
      by_cases hn : n = 0 <;> simp [hn]
  | d + 1, m, c, u, hmd => by
      dsimp only [polyComp]
      by_cases h : m = d + 1
      · subst h
        have hzero : polyComp d (polySingle (d + 1) c) u = polyZero := by
          rw [polyComp_congr d (polySingle (d + 1) c) polyZero u (by
            intro i hi
            dsimp only [polySingle, polyZero]
            have hne : i ≠ d + 1 := by omega
            simp [hne])]
          exact polyComp_zero d u
        rw [hzero, polyAdd_zero_left]
        dsimp only [polySingle]
        simp
      · have hle : m ≤ d := by omega
        rw [polyComp_single d m c u hle]
        dsimp only [polySingle]
        have hne : d + 1 ≠ m := fun e => h e.symm
        rw [if_neg hne, polySmul_zero_scalar, polyAdd_zero_right]

/-! ## Part 3 Proof: Cuspidal Rational Curve of Arithmetic Genus 1 -/

private lemma cuspX_eq_single {k : Type} [CommRing k] :
    (cuspX : Poly k) = polySingle 2 1 := rfl

private lemma cuspY_eq_single {k : Type} [CommRing k] :
    (cuspY : Poly k) = polySingle 3 1 := rfl

private lemma polyPow_cuspX {k : Type} [CommRing k] :
    ∀ m : Nat, polyPow (cuspX : Poly k) m = polySingle (2 * m) 1
  | 0 => rfl
  | m + 1 => by
      dsimp only [polyPow]
      rw [polyPow_cuspX m, cuspX_eq_single, polyMul_single_single, mul_one]
      have h : 2 * m + 2 = 2 * (m + 1) := by omega
      rw [h]

private lemma polyComp_cuspX {k : Type} [CommRing k] :
    ∀ (d : Nat) (P : Poly k) (n : Nat),
      polyComp d P cuspX n = if n % 2 = 0 ∧ n / 2 ≤ d then P (n / 2) else 0
  | 0, P, n => by
      dsimp only [polyComp, polyConst]
      by_cases hn : n = 0
      · subst hn; simp
      · have hnot : ¬ (n % 2 = 0 ∧ n / 2 ≤ 0) := by omega
        rw [if_neg hn, if_neg hnot]
  | d + 1, P, n => by
      dsimp only [polyComp, polyAdd, polySmul]
      rw [polyComp_cuspX d P n, polyPow_cuspX (d + 1)]
      dsimp only [polySingle]
      by_cases h : n = 2 * (d + 1)
      · subst h
        have h1 : ¬ ((2 * (d + 1)) % 2 = 0 ∧ (2 * (d + 1)) / 2 ≤ d) := by omega
        have h2 : (2 * (d + 1)) % 2 = 0 ∧ (2 * (d + 1)) / 2 ≤ d + 1 := by omega
        have hdiv : (2 * (d + 1)) / 2 = d + 1 := by omega
        rw [if_neg h1, zero_add, if_pos rfl, mul_one, if_pos h2, hdiv]
      · have hiff : (n % 2 = 0 ∧ n / 2 ≤ d + 1) ↔ (n % 2 = 0 ∧ n / 2 ≤ d) := by omega
        simp [h, hiff]

private lemma polyMul_cuspY_comp_cuspX {k : Type} [CommRing k] (d : Nat) (Q : Poly k) (n : Nat) :
    polyMul cuspY (polyComp d Q cuspX) n =
      if 3 ≤ n ∧ n % 2 = 1 ∧ (n - 3) / 2 ≤ d then Q ((n - 3) / 2) else 0 := by
  rw [cuspY_eq_single, polyMul_single_left, polyComp_cuspX]
  by_cases h3 : 3 ≤ n
  · have hmod : (n - 3) % 2 = 0 ↔ n % 2 = 1 := by omega
    simp [h3, hmod]
  · simp [h3]

private theorem part3_proof : Part3 := by
  intro k _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a) H^0(X, O_X(3p)) = span(1, t^2, t^3)
    intro f hdeg hcusp
    refine ⟨(f 0, f 2, f 3), ?_, ?_⟩
    · funext n
      dsimp only [polyAdd, polyConst, polySmul, cuspX, cuspY]
      match n with
      | 0 => simp
      | 1 => dsimp only [InCuspRing] at hcusp; simp [hcusp]
      | 2 => simp
      | 3 => simp
      | n + 4 =>
        have hgt : 3 < n + 4 := by omega
        simp [hdeg (n + 4) hgt]
    · intro ⟨a, b, c⟩ heq
      have h0 := congrFun heq 0
      have h2 := congrFun heq 2
      have h3 := congrFun heq 3
      dsimp only [polyAdd, polyConst, polySmul, cuspX, cuspY] at h0 h2 h3
      simp at h0 h2 h3
      exact Prod.ext h0.symm (Prod.ext h2.symm h3.symm)
  · -- (b1) affine plane cubic equation
    intro t; ring
  · -- (b2) point at infinity on plane cubic
    ring
  · -- (c) point separation on A^1_k
    intro t₁ t₂ h2 h3
    by_cases ht1 : t₁ = 0
    · subst ht1
      have ht2sq : t₂ ^ 2 = 0 := by rw [← h2]; ring
      have ht2 : t₂ = 0 := by
        by_contra hne
        have hmul : t₂ * t₂ = 0 := by rw [← sq]; exact ht2sq
        have := mul_eq_zero.mp hmul
        cases this with
        | inl h => exact hne h
        | inr h => exact hne h
      exact ht2.symm
    · have hsqne : t₁ ^ 2 ≠ 0 := by
        intro hz
        have hmul : t₁ * t₁ = 0 := by rw [← sq]; exact hz
        cases mul_eq_zero.mp hmul with
        | inl h => exact ht1 h
        | inr h => exact ht1 h
      have hprod : t₁ ^ 2 * t₁ = t₁ ^ 2 * t₂ := by
        calc
          t₁ ^ 2 * t₁ = t₁ ^ 3 := by ring
          _ = t₂ ^ 3 := h3
          _ = t₂ ^ 2 * t₂ := by ring
          _ = t₁ ^ 2 * t₂ := by rw [h2]
      exact mul_left_cancel₀ hsqne hprod
  · -- (d) smooth tangent separation in every characteristic
    intro t₀ ht₀ ⟨h2, h3⟩
    have hsq : t₀ ^ 2 = 0 := by
      calc
        t₀ ^ 2 = (3 : k) * t₀ ^ 2 - ((2 : k) * t₀) * t₀ := by ring
        _ = 0 - 0 * t₀ := by rw [h3, h2]
        _ = 0 := by ring
    have hmul : t₀ * t₀ = 0 := by rw [← sq]; exact hsq
    cases mul_eq_zero.mp hmul with
    | inl h => exact ht₀ h
    | inr h => exact ht₀ h
  · -- (e1) y^2 = x^3 in polynomial ring
    rw [cuspY_eq_single, polyMul_single_single, polyPow_cuspX 3]
    simp
  · -- (e2) coordinate ring isomorphism k[x, y]/(y^2 - x^3) ≅ A_cusp
    intro d f hdeg hcusp
    let P : Poly k := fun m => if m ≤ d then f (2 * m) else 0
    let Q : Poly k := fun m => if m ≤ d then f (2 * m + 3) else 0
    refine ⟨(P, Q), ⟨?_, ?_, ?_⟩, ?_⟩
    · intro m hm
      dsimp only [P]
      have hnot : ¬ (m ≤ d) := by omega
      simp [hnot]
    · intro m hm
      dsimp only [Q]
      have hnot : ¬ (m ≤ d) := by omega
      simp [hnot]
    · funext n
      dsimp only [polyAdd]
      rw [polyComp_cuspX, polyMul_cuspY_comp_cuspX]
      by_cases hmod : n % 2 = 0
      · have hnot1 : ¬ (3 ≤ n ∧ n % 2 = 1 ∧ (n - 3) / 2 ≤ d) := by omega
        rw [if_neg hnot1, add_zero]
        by_cases hle : n / 2 ≤ d
        · rw [if_pos ⟨hmod, hle⟩]
          dsimp only [P]
          rw [if_pos hle, show 2 * (n / 2) = n by omega]
        · rw [if_neg (fun h => hle h.2)]
          exact hdeg n (by omega)
      · have hmod1 : n % 2 = 1 := by omega
        have hnot0 : ¬ (n % 2 = 0 ∧ n / 2 ≤ d) := by omega
        rw [if_neg hnot0, zero_add]
        by_cases h3 : 3 ≤ n
        · by_cases hle : (n - 3) / 2 ≤ d
          · rw [if_pos ⟨h3, hmod1, hle⟩]
            dsimp only [Q]
            rw [if_pos hle, show 2 * ((n - 3) / 2) + 3 = n by omega]
          · rw [if_neg (fun h => hle h.2.2)]
            exact hdeg n (by omega)
        · have hn1 : n = 1 := by omega
          subst hn1
          dsimp only [InCuspRing] at hcusp
          simp [hcusp]
    · intro ⟨P', Q'⟩ ⟨hP', hQ', heq⟩
      apply Prod.ext
      · funext m
        dsimp only [P]
        by_cases hmd : m ≤ d
        · rw [if_pos hmd]
          have hm := congrFun heq (2 * m)
          dsimp only [polyAdd] at hm
          rw [polyComp_cuspX, polyMul_cuspY_comp_cuspX] at hm
          have h1 : (2 * m) % 2 = 0 ∧ (2 * m) / 2 ≤ d := by omega
          have h2 : ¬ (3 ≤ 2 * m ∧ (2 * m) % 2 = 1 ∧ (2 * m - 3) / 2 ≤ d) := by omega
          rw [if_pos h1, if_neg h2, add_zero, show (2 * m) / 2 = m by omega] at hm
          exact hm.symm
        · rw [if_neg hmd]
          exact hP' m (by omega)
      · funext m
        dsimp only [Q]
        by_cases hmd : m ≤ d
        · rw [if_pos hmd]
          have hm := congrFun heq (2 * m + 3)
          dsimp only [polyAdd] at hm
          rw [polyComp_cuspX, polyMul_cuspY_comp_cuspX] at hm
          have h1 : ¬ ((2 * m + 3) % 2 = 0 ∧ (2 * m + 3) / 2 ≤ d) := by omega
          have h2 : 3 ≤ 2 * m + 3 ∧ (2 * m + 3) % 2 = 1 ∧ (2 * m + 3 - 3) / 2 ≤ d := by omega
          rw [if_neg h1, if_pos h2, zero_add, show (2 * m + 3 - 3) / 2 = m by omega] at hm
          exact hm.symm
        · rw [if_neg hmd]
          exact hQ' m (by omega)
  · -- (f1) m_{q_0}^2 vanishes on coeffs 0, 2, 3
    intro g h ⟨hg0, hg1⟩ ⟨hh0, hh1⟩
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [polyMul, finSum]; rw [hg0]; ring
    · dsimp only [polyMul, finSum]; rw [hg0, hg1, hh0]; ring
    · dsimp only [polyMul, finSum]; rw [hg0, hg1, hh0, hh1]; ring
  · -- (f2) H^0(O_X(3p)) bijects onto (f 0, f 2, f 3)
    intro a b c
    let f : Poly k := fun n => if n = 0 then a else if n = 2 then b else if n = 3 then c else 0
    refine ⟨f, ⟨?_, rfl, rfl, rfl, rfl⟩, ?_⟩
    · intro n hn
      dsimp only [f]
      have h0 : n ≠ 0 := by omega
      have h2 : n ≠ 2 := by omega
      have h3 : n ≠ 3 := by omega
      simp [h0, h2, h3]
    · intro f' ⟨hdeg, hf1, hf0, hf2, hf3⟩
      funext n
      dsimp only [f]
      match n with
      | 0 => simpa using hf0
      | 1 => dsimp only [InCuspRing] at hf1; simpa using hf1
      | 2 => simpa using hf2
      | 3 => simpa using hf3
      | n + 4 =>
        simp [hdeg (n + 4) (by omega)]

/-! ## Part 4 Proof: Nodal Rational Curve of Arithmetic Genus 1 -/

private lemma nodeU_degLe {k : Type} [CommRing k] : DegLe 2 (nodeU : Poly k) := by
  intro n hn
  dsimp only [nodeU]
  have h1 : n ≠ 2 := by omega
  have h2 : n ≠ 1 := by omega
  simp [h1, h2]

private lemma nodeV_degLe {k : Type} [CommRing k] : DegLe 3 (nodeV : Poly k) := by
  intro n hn
  dsimp only [nodeV]
  have h1 : n ≠ 3 := by omega
  have h2 : n ≠ 2 := by omega
  simp [h1, h2]

private lemma polyPow_nodeU_deg_top {k : Type} [CommRing k] :
    ∀ m : Nat, DegLe (2 * m) (polyPow (nodeU : Poly k) m) ∧ polyPow (nodeU : Poly k) m (2 * m) = 1
  | 0 => by
      refine ⟨?_, rfl⟩
      intro n hn
      dsimp only [polyPow, polyConst]
      have hne : n ≠ 0 := by omega
      simp [hne]
  | m + 1 => by
      obtain ⟨hdeg, htop⟩ := polyPow_nodeU_deg_top (k := k) m
      dsimp only [polyPow]
      have hdeg' : DegLe (2 * m + 2) (polyMul (polyPow (nodeU : Poly k) m) nodeU) :=
        polyMul_degLe hdeg nodeU_degLe
      have htop' : polyMul (polyPow (nodeU : Poly k) m) nodeU (2 * m + 2) = 1 := by
        rw [polyMul_top hdeg nodeU_degLe, htop]
        dsimp only [nodeU]
        simp
      have heq : 2 * m + 2 = 2 * (m + 1) := by omega
      rw [← heq]
      exact ⟨hdeg', htop'⟩

private lemma nodeV_mul_powU_deg_top {k : Type} [CommRing k] (m : Nat) :
    DegLe (2 * m + 3) (polyMul (nodeV : Poly k) (polyPow (nodeU : Poly k) m)) ∧
    polyMul (nodeV : Poly k) (polyPow (nodeU : Poly k) m) (2 * m + 3) = 1 := by
  obtain ⟨hdegU, htopU⟩ := polyPow_nodeU_deg_top (k := k) m
  have hdeg : DegLe (3 + 2 * m) (polyMul (nodeV : Poly k) (polyPow (nodeU : Poly k) m)) :=
    polyMul_degLe (nodeV_degLe (k := k)) hdegU
  have htop : polyMul (nodeV : Poly k) (polyPow (nodeU : Poly k) m) (3 + 2 * m) = 1 := by
    rw [polyMul_top (nodeV_degLe (k := k)) hdegU, htopU]
    dsimp only [nodeV]
    simp
  have heq : 3 + 2 * m = 2 * m + 3 := by omega
  rw [← heq]
  exact ⟨hdeg, htop⟩

private lemma nodeU_eval_01 {k : Type} [CommRing k] :
    polyEval 2 (nodeU : Poly k) 0 = 0 ∧ polyEval 2 (nodeU : Poly k) 1 = 0 := by
  constructor <;> (dsimp only [polyEval, finSum, nodeU]; simp)

private lemma nodeV_eval_01 {k : Type} [CommRing k] :
    polyEval 3 (nodeV : Poly k) 0 = 0 ∧ polyEval 3 (nodeV : Poly k) 1 = 0 := by
  constructor <;> (dsimp only [polyEval, finSum, nodeV]; simp)

private lemma polyPow_nodeU_eval_01 {k : Type} [CommRing k] :
    ∀ m : Nat, 1 ≤ m →
      polyEval (2 * m) (polyPow (nodeU : Poly k) m) 0 = 0 ∧
      polyEval (2 * m) (polyPow (nodeU : Poly k) m) 1 = 0
  | 0, hm => by omega
  | m + 1, _ => by
      obtain ⟨hdegU, _⟩ := polyPow_nodeU_deg_top (k := k) m
      dsimp only [polyPow]
      have heq : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [heq]
      constructor
      · rw [polyEval_mul (2 * m) 2 _ _ 0 hdegU nodeU_degLe, nodeU_eval_01.1, mul_zero]
      · rw [polyEval_mul (2 * m) 2 _ _ 1 hdegU nodeU_degLe, nodeU_eval_01.2, mul_zero]

private lemma nodeV_mul_powU_eval_01 {k : Type} [CommRing k] (m : Nat) :
    polyEval (2 * m + 3) (polyMul nodeV (polyPow (nodeU : Poly k) m)) 0 = 0 ∧
    polyEval (2 * m + 3) (polyMul nodeV (polyPow (nodeU : Poly k) m)) 1 = 0 := by
  obtain ⟨hdegU, _⟩ := polyPow_nodeU_deg_top (k := k) m
  have heq : 2 * m + 3 = 3 + 2 * m := by omega
  rw [heq]
  constructor
  · rw [polyEval_mul 3 (2 * m) _ _ 0 nodeV_degLe hdegU, nodeV_eval_01.1, zero_mul]
  · rw [polyEval_mul 3 (2 * m) _ _ 1 nodeV_degLe hdegU, nodeV_eval_01.2, zero_mul]

private lemma polyComp_nodeU_degLe {k : Type} [CommRing k] :
    ∀ (d B : Nat) (P : Poly k),
      (∀ i, i ≤ d → 2 * i > B → P i = 0) → DegLe B (polyComp d P nodeU)
  | 0, B, P, _ => by
      intro n hn
      dsimp only [polyComp, polyConst]
      have hne : n ≠ 0 := by omega
      simp [hne]
  | d + 1, B, P, hP => by
      intro n hn
      dsimp only [polyComp, polyAdd, polySmul]
      rw [polyComp_nodeU_degLe d B P (fun i hi => hP i (Nat.le_succ_of_le hi)) n hn, zero_add]
      by_cases hgt : 2 * (d + 1) > B
      · rw [hP (d + 1) (Nat.le_refl _) hgt, zero_mul]
      · have hdeg := (polyPow_nodeU_deg_top (k := k) (d + 1)).1
        rw [hdeg n (by omega), mul_zero]

private lemma nodeV_mul_polyComp_nodeU_degLe {k : Type} [CommRing k] :
    ∀ (d B : Nat) (R : Poly k),
      (∀ i, i ≤ d → 2 * i + 3 > B → R i = 0) → DegLe B (polyMul nodeV (polyComp d R nodeU))
  | 0, B, R, hR => by
      intro n hn
      dsimp only [polyComp]
      by_cases hgt : 3 > B
      · have hr0 : R 0 = 0 := hR 0 (Nat.le_refl 0) (by omega)
        rw [hr0]
        have hcz : polyConst (0 : k) = polyZero := by
          funext j; dsimp only [polyConst, polyZero]; by_cases hj : j = 0 <;> simp [hj]
        rw [hcz, polyMul_zero_right]
        rfl
      · have hdegC : DegLe 0 (polyConst (R 0)) := by
          intro j hj
          dsimp only [polyConst]
          have hne : j ≠ 0 := by omega
          simp [hne]
        have hdegM : DegLe (3 + 0) (polyMul nodeV (polyConst (R 0))) := polyMul_degLe nodeV_degLe hdegC
        exact hdegM n (by omega)
  | d + 1, B, R, hR => by
      intro n hn
      dsimp only [polyComp]
      rw [polyMul_add_right, polyMul_smul_right]
      dsimp only [polyAdd, polySmul]
      rw [nodeV_mul_polyComp_nodeU_degLe d B R (fun i hi => hR i (Nat.le_succ_of_le hi)) n hn, zero_add]
      by_cases hgt : 2 * (d + 1) + 3 > B
      · rw [hR (d + 1) (Nat.le_refl _) hgt, zero_mul]
      · have hdeg := (nodeV_mul_powU_deg_top (k := k) (d + 1)).1
        rw [hdeg n (by omega), mul_zero]

private lemma polyComp_nodeU_top_even {k : Type} [CommRing k]
    (d m : Nat) (P : Poly k) (hmd : m ≤ d) (hP : DegLe m P) :
    polyComp d P nodeU (2 * m) = P m := by
  rw [polyComp_extend m d P nodeU hmd hP]
  cases m with
  | zero =>
    dsimp only [polyComp, polyConst]; simp
  | succ m =>
    dsimp only [polyComp, polyAdd, polySmul]
    have hprev : DegLe (2 * m) (polyComp m P nodeU) :=
      polyComp_nodeU_degLe m (2 * m) P (fun i hi hgt => by omega)
    rw [hprev (2 * (m + 1)) (by omega), zero_add]
    rw [(polyPow_nodeU_deg_top (k := k) (m + 1)).2, mul_one]

private lemma nodeV_mul_polyComp_nodeU_top_odd {k : Type} [CommRing k]
    (d m : Nat) (R : Poly k) (hmd : m ≤ d) (hR : DegLe m R) :
    polyMul nodeV (polyComp d R nodeU) (2 * m + 3) = R m := by
  rw [polyComp_extend m d R nodeU hmd hR]
  cases m with
  | zero =>
    dsimp only [polyComp]
    have hc : polyConst (R 0) = polySmul (R 0) (polyPow (nodeU : Poly k) 0) := by
      funext n; dsimp only [polyConst, polySmul, polyPow]; by_cases hn : n = 0 <;> simp [hn]
    rw [hc, polyMul_smul_right]
    dsimp only [polySmul]
    rw [(nodeV_mul_powU_deg_top (k := k) 0).2, mul_one]
  | succ m =>
    dsimp only [polyComp]
    rw [polyMul_add_right, polyMul_smul_right]
    dsimp only [polyAdd, polySmul]
    have hprev : DegLe (2 * m + 3) (polyMul nodeV (polyComp m R nodeU)) :=
      nodeV_mul_polyComp_nodeU_degLe m (2 * m + 3) R (fun i hi hgt => by omega)
    rw [hprev (2 * (m + 1) + 3) (by omega), zero_add]
    rw [(nodeV_mul_powU_deg_top (k := k) (m + 1)).2, mul_one]

private lemma node_unique_zero_aux {k : Type} [CommRing k] (d : Nat) :
    ∀ (K : Nat) (P R : Poly k),
      DegLe d P → DegLe d R →
      (∀ i, 2 * i > K → P i = 0) →
      (∀ i, 2 * i + 3 > K → R i = 0) →
      polyAdd (polyComp d P nodeU) (polyMul nodeV (polyComp d R nodeU)) = polyZero →
      P = polyZero ∧ R = polyZero
  | 0, P, R, _, _, hP, hR, heq => by
      have hR0 : R = polyZero := by
        funext i; exact hR i (by omega)
      rw [hR0, polyComp_zero, polyMul_zero_right, polyAdd_zero_right] at heq
      have hP0 : P 0 = 0 := by
        have hdeg0 : DegLe 0 P := fun i hi => hP i (by omega)
        have htop := polyComp_nodeU_top_even d 0 P (Nat.zero_le d) hdeg0
        have h0 := congrFun heq 0
        dsimp only [polyZero] at h0
        simpa [htop] using h0
      refine ⟨?_, hR0⟩
      funext i
      cases i with
      | zero => exact hP0
      | succ i => exact hP (i + 1) (by omega)
  | K + 1, P, R, hdP, hdR, hP, hR, heq => by
      by_cases heven : (K + 1) % 2 = 0
      · let m := (K + 1) / 2
        have h2m : 2 * m = K + 1 := by omega
        have hPm : P m = 0 := by
          by_cases hmd : m ≤ d
          · have hdegP : DegLe m P := fun i hi => hP i (by omega)
            have hdegR : DegLe K (polyMul nodeV (polyComp d R nodeU)) :=
              nodeV_mul_polyComp_nodeU_degLe d K R (fun i _ hgt => hR i (by omega))
            have hval := congrFun heq (2 * m)
            dsimp only [polyAdd, polyZero] at hval
            rw [polyComp_nodeU_top_even d m P hmd hdegP, hdegR (2 * m) (by omega), add_zero] at hval
            exact hval
          · exact hdP m (by omega)
        exact node_unique_zero_aux d K P R hdP hdR
          (fun i hi => by
            by_cases him : i = m
            · subst him; exact hPm
            · exact hP i (by omega))
          (fun i hi => hR i (by omega))
          heq
      · by_cases h3 : 3 ≤ K + 1
        · let m := (K + 1 - 3) / 2
          have h2m3 : 2 * m + 3 = K + 1 := by omega
          have hRm : R m = 0 := by
            by_cases hmd : m ≤ d
            · have hdegR : DegLe m R := fun i hi => hR i (by omega)
              have hdegP : DegLe K (polyComp d P nodeU) :=
                polyComp_nodeU_degLe d K P (fun i _ hgt => hP i (by omega))
              have hval := congrFun heq (2 * m + 3)
              dsimp only [polyAdd, polyZero] at hval
              rw [hdegP (2 * m + 3) (by omega), zero_add,
                  nodeV_mul_polyComp_nodeU_top_odd d m R hmd hdegR] at hval
              exact hval
            · exact hdR m (by omega)
          exact node_unique_zero_aux d K P R hdP hdR
            (fun i hi => hP i (by omega))
            (fun i hi => by
              by_cases him : i = m
              · subst him; exact hRm
              · exact hR i (by omega))
            heq
        · exact node_unique_zero_aux d K P R hdP hdR
            (fun i hi => hP i (by omega))
            (fun i hi => hR i (by omega))
            heq

private lemma node_exists_decomp {k : Type} [CommRing k] :
    ∀ (d : Nat) (f : Poly k), InNodeRing d f →
      ∃ P R : Poly k, DegLe d P ∧ DegLe d R ∧
        f = polyAdd (polyComp d P nodeU) (polyMul nodeV (polyComp d R nodeU))
  | 0, f, ⟨hdeg, _⟩ => by
      refine ⟨polyConst (f 0), polyZero, ?_, ?_, ?_⟩
      · intro n hn
        dsimp only [polyConst]
        have hne : n ≠ 0 := by omega
        simp [hne]
      · intro n _; rfl
      · rw [polyComp_zero, polyMul_zero_right, polyAdd_zero_right]
        funext n
        dsimp only [polyComp, polyConst]
        by_cases hn : n = 0
        · subst hn; simp
        · simp [hn, hdeg n (by omega)]
  | 1, f, ⟨hdeg, heval⟩ => by
      dsimp only [polyEval, finSum] at heval
      have hf1 : f 1 = 0 := by
        have h : f 0 * (0 : k) ^ 0 + f 1 * (0 : k) ^ 1 = f 0 * (1 : k) ^ 0 + f 1 * (1 : k) ^ 1 := heval
        simp only [pow_zero, pow_one, mul_one, mul_zero, add_zero] at h
        have h' : f 0 + f 1 - f 0 = f 0 - f 0 := congrArg (fun x => x - f 0) h.symm
        calc
          f 1 = f 0 + f 1 - f 0 := by ring
          _ = f 0 - f 0 := h'
          _ = 0 := by ring
      refine ⟨polyConst (f 0), polyZero, ?_, ?_, ?_⟩
      · intro n hn
        dsimp only [polyConst]
        have hne : n ≠ 0 := by omega
        simp [hne]
      · intro n _; rfl
      · rw [polyComp_zero, polyMul_zero_right, polyAdd_zero_right]
        funext n
        dsimp only [polyComp, polyAdd, polyConst, polySmul, polyZero]
        match n with
        | 0 => simp
        | 1 => simp [hf1]
        | n + 2 => simp [hdeg (n + 2) (by omega)]
  | d + 2, f, ⟨hdeg, heval⟩ => by
      by_cases heven : (d + 2) % 2 = 0
      · let m := (d + 2) / 2
        have h2m : 2 * m = d + 2 := by omega
        have hm1 : 1 ≤ m := by omega
        have hmle : m ≤ d + 2 := by omega
        let c : k := f (d + 2)
        let term : Poly k := polySmul c (polyPow nodeU m)
        let f' : Poly k := polySub f term
        have hdegTerm : DegLe (d + 2) term := by
          intro n hn
          dsimp only [term, polySmul]
          rw [(polyPow_nodeU_deg_top (k := k) m).1 n (by omega), mul_zero]
        have hdeg' : DegLe (d + 1) f' := by
          intro n hn
          dsimp only [f', polySub, term, polySmul]
          by_cases htop : n = d + 2
          · subst htop
            rw [← h2m, (polyPow_nodeU_deg_top (k := k) m).2]
            dsimp only [c]
            rw [h2m]
            ring
          · rw [hdeg n (by omega), (polyPow_nodeU_deg_top (k := k) m).1 n (by omega)]
            ring
        have hevalTerm : polyEval (d + 2) term 0 = 0 ∧ polyEval (d + 2) term 1 = 0 := by
          dsimp only [term]
          rw [polyEval_smul, polyEval_smul, ← h2m]
          have h01 := polyPow_nodeU_eval_01 (k := k) m hm1
          rw [h01.1, h01.2]
          exact ⟨mul_zero c, mul_zero c⟩
        have heval' : polyEval (d + 1) f' 0 = polyEval (d + 1) f' 1 := by
          rw [← polyEval_extend hdeg' (Nat.le_succ (d + 1)) 0,
              ← polyEval_extend hdeg' (Nat.le_succ (d + 1)) 1]
          have hsub : f' = polyAdd f (polySmul (-1 : k) term) := polySub_eq_add_neg f term
          rw [hsub, polyEval_add, polyEval_add, polyEval_smul _ (-1 : k), polyEval_smul _ (-1 : k)]
          change polyEval (d + 2) f 0 + (-1 : k) * polyEval (d + 2) term 0 =
                 polyEval (d + 2) f 1 + (-1 : k) * polyEval (d + 2) term 1
          rw [hevalTerm.1, hevalTerm.2, mul_zero, add_zero, add_zero]
          exact heval
        obtain ⟨P', R', hP', hR', hf'eq⟩ := node_exists_decomp (d + 1) f' ⟨hdeg', heval'⟩
        let P : Poly k := polyAdd P' (polySingle m c)
        refine ⟨P, R', ?_, ?_, ?_⟩
        · intro n hn
          dsimp only [P, polyAdd, polySingle]
          have hne : n ≠ m := by omega
          rw [hP' n (by omega), if_neg hne, add_zero]
        · intro n hn; exact hR' n (by omega)
        · have hPcomp : polyComp (d + 2) P nodeU = polyAdd (polyComp (d + 1) P' nodeU) term := by
            dsimp only [P]
            rw [polyComp_add, polyComp_extend (d + 1) (d + 2) P' nodeU (Nat.le_succ _) hP',
                polyComp_single (d + 2) m c nodeU hmle]
          have hRcomp : polyComp (d + 2) R' nodeU = polyComp (d + 1) R' nodeU :=
            polyComp_extend (d + 1) (d + 2) R' nodeU (Nat.le_succ _) hR'
          rw [hPcomp, hRcomp]
          funext n
          have hn := congrFun hf'eq n
          dsimp only [f', polySub, polyAdd] at hn ⊢
          calc
            f n = (f n - term n) + term n := by ring
            _ = (polyComp (d + 1) P' nodeU n + polyMul nodeV (polyComp (d + 1) R' nodeU) n) + term n := by
                  rw [hn]
            _ = (polyComp (d + 1) P' nodeU n + term n) + polyMul nodeV (polyComp (d + 1) R' nodeU) n := by
                  ring
      · let m := (d + 2 - 3) / 2
        have h2m3 : 2 * m + 3 = d + 2 := by omega
        have hmle : m ≤ d + 2 := by omega
        let c : k := f (d + 2)
        let term : Poly k := polySmul c (polyMul nodeV (polyPow nodeU m))
        let f' : Poly k := polySub f term
        have hdeg' : DegLe (d + 1) f' := by
          intro n hn
          dsimp only [f', polySub, term, polySmul]
          by_cases htop : n = d + 2
          · subst htop
            rw [← h2m3, (nodeV_mul_powU_deg_top (k := k) m).2]
            dsimp only [c]
            rw [h2m3]
            ring
          · rw [hdeg n (by omega), (nodeV_mul_powU_deg_top (k := k) m).1 n (by omega)]
            ring
        have hevalTerm : polyEval (d + 2) term 0 = 0 ∧ polyEval (d + 2) term 1 = 0 := by
          dsimp only [term]
          rw [polyEval_smul, polyEval_smul, ← h2m3]
          have h01 := nodeV_mul_powU_eval_01 (k := k) m
          rw [h01.1, h01.2]
          exact ⟨mul_zero c, mul_zero c⟩
        have heval' : polyEval (d + 1) f' 0 = polyEval (d + 1) f' 1 := by
          rw [← polyEval_extend hdeg' (Nat.le_succ (d + 1)) 0,
              ← polyEval_extend hdeg' (Nat.le_succ (d + 1)) 1]
          have hsub : f' = polyAdd f (polySmul (-1 : k) term) := polySub_eq_add_neg f term
          rw [hsub, polyEval_add, polyEval_add, polyEval_smul _ (-1 : k), polyEval_smul _ (-1 : k)]
          change polyEval (d + 2) f 0 + (-1 : k) * polyEval (d + 2) term 0 =
                 polyEval (d + 2) f 1 + (-1 : k) * polyEval (d + 2) term 1
          rw [hevalTerm.1, hevalTerm.2, mul_zero, add_zero, add_zero]
          exact heval
        obtain ⟨P', R', hP', hR', hf'eq⟩ := node_exists_decomp (d + 1) f' ⟨hdeg', heval'⟩
        let R : Poly k := polyAdd R' (polySingle m c)
        refine ⟨P', R, ?_, ?_, ?_⟩
        · intro n hn; exact hP' n (by omega)
        · intro n hn
          dsimp only [R, polyAdd, polySingle]
          have hne : n ≠ m := by omega
          rw [hR' n (by omega), if_neg hne, add_zero]
        · have hPcomp : polyComp (d + 2) P' nodeU = polyComp (d + 1) P' nodeU :=
            polyComp_extend (d + 1) (d + 2) P' nodeU (Nat.le_succ _) hP'
          have hRcomp : polyMul nodeV (polyComp (d + 2) R nodeU) =
              polyAdd (polyMul nodeV (polyComp (d + 1) R' nodeU)) term := by
            dsimp only [R]
            rw [polyComp_add, polyComp_extend (d + 1) (d + 2) R' nodeU (Nat.le_succ _) hR',
                polyComp_single (d + 2) m c nodeU hmle, polyMul_add_right, polyMul_smul_right]
          rw [hPcomp, hRcomp]
          funext n
          have hn := congrFun hf'eq n
          dsimp only [f', polySub, polyAdd] at hn ⊢
          calc
            f n = (f n - term n) + term n := by ring
            _ = (polyComp (d + 1) P' nodeU n + polyMul nodeV (polyComp (d + 1) R' nodeU) n) + term n := by
                  rw [hn]
            _ = polyComp (d + 1) P' nodeU n + (polyMul nodeV (polyComp (d + 1) R' nodeU) n + term n) := by
                  ring

private theorem part4_proof : Part4 := by
  intro k _
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (a) H^0(X, O_X(3p)) = span(1, u, v)
    intro f ⟨hdeg, heval⟩
    have hsum0 : f 1 + f 2 + f 3 = 0 := by
      dsimp only [polyEval, finSum] at heval
      simp at heval
      have h' : (f 0 + f 1 + f 2 + f 3) - f 0 = f 0 - f 0 := congrArg (fun x => x - f 0) heval.symm
      calc
        f 1 + f 2 + f 3 = (f 0 + f 1 + f 2 + f 3) - f 0 := by ring
        _ = f 0 - f 0 := h'
        _ = 0 := by ring
    refine ⟨(f 0, -f 1, f 3), ?_, ?_⟩
    · funext n
      dsimp only [polyAdd, polyConst, polySmul, nodeU, nodeV]
      match n with
      | 0 => simp
      | 1 => simp
      | 2 =>
        simp
        have h2 : f 2 = -(f 1) - f 3 := by
          calc
            f 2 = (f 1 + f 2 + f 3) - f 1 - f 3 := by ring
            _ = 0 - f 1 - f 3 := by rw [hsum0]
            _ = -(f 1) - f 3 := by ring
        rw [h2]; ring
      | 3 => simp
      | n + 4 =>
        simp [hdeg (n + 4) (by omega)]
    · intro ⟨a, b, c⟩ heq
      have h0 := congrFun heq 0
      have h1 := congrFun heq 1
      have h3 := congrFun heq 3
      dsimp only [polyAdd, polyConst, polySmul, nodeU, nodeV] at h0 h1 h3
      simp at h0 h1 h3
      have hb : b = -f 1 := by
        calc
          b = -(-b) := by ring
          _ = -f 1 := by rw [← h1]
      exact Prod.ext h0.symm (Prod.ext hb h3.symm)
  · -- (b1) affine plane cubic equation v^2 - u v - u^3 = 0
    intro t; dsimp only; ring
  · -- (b2) point at infinity on plane cubic
    ring
  · -- (c) point separation on A^1_k / {0 ~ 1}
    intro t₁ t₂
    constructor
    · intro ⟨hu, hv⟩
      by_cases hu0 : t₁ ^ 2 - t₁ = 0
      · have hfac1 : t₁ * (t₁ - 1) = 0 := by
          calc t₁ * (t₁ - 1) = t₁ ^ 2 - t₁ := by ring
            _ = 0 := hu0
        have hfac2 : t₂ * (t₂ - 1) = 0 := by
          calc t₂ * (t₂ - 1) = t₂ ^ 2 - t₂ := by ring
            _ = t₁ ^ 2 - t₁ := hu.symm
            _ = 0 := hu0
        right
        constructor
        · cases mul_eq_zero.mp hfac1 with
          | inl h => exact Or.inl h
          | inr h => exact Or.inr (sub_eq_zero.mp h)
        · cases mul_eq_zero.mp hfac2 with
          | inl h => exact Or.inl h
          | inr h => exact Or.inr (sub_eq_zero.mp h)
      · left
        have hprod : (t₁ ^ 2 - t₁) * t₁ = (t₁ ^ 2 - t₁) * t₂ := by
          calc
            (t₁ ^ 2 - t₁) * t₁ = t₁ ^ 3 - t₁ ^ 2 := by ring
            _ = t₂ ^ 3 - t₂ ^ 2 := hv
            _ = (t₂ ^ 2 - t₂) * t₂ := by ring
            _ = (t₁ ^ 2 - t₁) * t₂ := by rw [hu]
        exact mul_left_cancel₀ hu0 hprod
    · intro h
      cases h with
      | inl heq => subst heq; exact ⟨rfl, rfl⟩
      | inr h01 =>
        rcases h01 with ⟨h1 | h1, h2 | h2⟩ <;> subst h1 <;> subst h2 <;> constructor <;> ring
  · -- (d) smooth tangent separation in every characteristic
    intro t₀ h0 h1 ⟨hu', hv'⟩
    have hu0 : t₀ * (t₀ - 1) = 0 := by
      calc
        t₀ * (t₀ - 1) = ((3 : k) * t₀ ^ 2 - (2 : k) * t₀) - t₀ * ((2 : k) * t₀ - 1) := by ring
        _ = 0 - t₀ * 0 := by rw [hv', hu']
        _ = 0 := by ring
    cases mul_eq_zero.mp hu0 with
    | inl h => exact h0 h
    | inr h => exact h1 (sub_eq_zero.mp h)
  · -- (e1) v^2 = u v + u^3 in polynomial ring
    funext n
    have hdegL : DegLe 6 (polyMul (nodeV : Poly k) nodeV) := polyMul_degLe nodeV_degLe nodeV_degLe
    have hdegUV : DegLe 5 (polyMul (nodeU : Poly k) nodeV) := polyMul_degLe nodeU_degLe nodeV_degLe
    have hdegU3 : DegLe 6 (polyPow (nodeU : Poly k) 3) := (polyPow_nodeU_deg_top (k := k) 3).1
    match n with
    | 0 => simp [polyMul, polyAdd, polyPow, polyConst, finSum, nodeU, nodeV]
    | 1 => simp [polyMul, polyAdd, polyPow, polyConst, finSum, nodeU, nodeV]
    | 2 => simp [polyMul, polyAdd, polyPow, polyConst, finSum, nodeU, nodeV]
    | 3 => simp [polyMul, polyAdd, polyPow, polyConst, finSum, nodeU, nodeV]
    | 4 => simp [polyMul, polyAdd, polyPow, polyConst, finSum, nodeU, nodeV]
    | 5 => simp [polyMul, polyAdd, polyPow, polyConst, finSum, nodeU, nodeV]
    | 6 => simp [polyMul, polyAdd, polyPow, polyConst, finSum, nodeU, nodeV]
    | n + 7 =>
      dsimp only [polyAdd]
      rw [hdegL (n + 7) (by omega), hdegUV (n + 7) (by omega), hdegU3 (n + 7) (by omega), add_zero]
  · -- (e2) coordinate ring isomorphism k[x, y]/(y^2 - x y - x^3) ≅ A_node
    intro d f hf
    obtain ⟨P, R, hP, hR, hfeq⟩ := node_exists_decomp d f hf
    refine ⟨(P, R), ⟨hP, hR, hfeq⟩, ?_⟩
    intro ⟨P', R'⟩ ⟨hP', hR', hf'eq⟩
    dsimp only at hP' hR' hf'eq
    let dP : Poly k := polySub P' P
    let dR : Poly k := polySub R' R
    have hdP : DegLe d dP := by
      intro n hn; dsimp only [dP, polySub]; rw [hP' n hn, hP n hn, sub_self]
    have hdR : DegLe d dR := by
      intro n hn; dsimp only [dR, polySub]; rw [hR' n hn, hR n hn, sub_self]
    have hzero : polyAdd (polyComp d dP nodeU) (polyMul nodeV (polyComp d dR nodeU)) = polyZero := by
      have hPsub : polyComp d dP nodeU = polyAdd (polyComp d P' nodeU) (polySmul (-1 : k) (polyComp d P nodeU)) := by
        dsimp only [dP]; rw [polySub_eq_add_neg, polyComp_add, polyComp_smul]
      have hRsub : polyMul nodeV (polyComp d dR nodeU) =
          polyAdd (polyMul nodeV (polyComp d R' nodeU)) (polySmul (-1 : k) (polyMul nodeV (polyComp d R nodeU))) := by
        dsimp only [dR]; rw [polySub_eq_add_neg, polyComp_add, polyComp_smul, polyMul_add_right, polyMul_smul_right]
      rw [hPsub, hRsub]
      funext n
      have h1 := congrFun hfeq n
      have h2 := congrFun hf'eq n
      dsimp only [polyAdd, polySmul, polyZero] at h1 h2 ⊢
      have heqn : polyComp d P' nodeU n + polyMul nodeV (polyComp d R' nodeU) n =
          polyComp d P nodeU n + polyMul nodeV (polyComp d R nodeU) n := h2.symm.trans h1
      calc
        (polyComp d P' nodeU n + (-1) * polyComp d P nodeU n) +
          (polyMul nodeV (polyComp d R' nodeU) n + (-1) * polyMul nodeV (polyComp d R nodeU) n)
            = (polyComp d P' nodeU n + polyMul nodeV (polyComp d R' nodeU) n) -
              (polyComp d P nodeU n + polyMul nodeV (polyComp d R nodeU) n) := by ring
        _ = 0 := sub_eq_zero.mpr heqn
    obtain ⟨hdPz, hdRz⟩ := node_unique_zero_aux d (2 * d + 3) dP dR hdP hdR
      (fun i hi => hdP i (by omega)) (fun i hi => hdR i (by omega)) hzero
    apply Prod.ext
    · funext n
      have hn := congrFun hdPz n
      dsimp only [dP, polySub, polyZero] at hn
      exact sub_eq_zero.mp hn
    · funext n
      have hn := congrFun hdRz n
      dsimp only [dR, polySub, polyZero] at hn
      exact sub_eq_zero.mp hn
  · -- (f1) m_{q_0}^2 vanishes under f ↦ (f(0), f'(0), f'(1))
    intro d₁ d₂ g h ⟨hgDeg, hg0, hg1⟩ ⟨hhDeg, hh0, hh1⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [polyEval_mul d₁ d₂ g h 0 hgDeg hhDeg, hg0, zero_mul]
    · rw [polyEval_deriv_mul hgDeg hhDeg 0, hg0, hh0]; ring
    · rw [polyEval_deriv_mul hgDeg hhDeg 1, hg1, hh1]; ring
  · -- (f2) H^0(O_X(3p)) bijects onto (f(0), f'(0), f'(1))
    intro a b c
    -- Basis values:
    -- 1     ↦ (1, 0, 0)
    -- u     ↦ (0, -1, 1)
    -- v     ↦ (0, 0, 1)
    -- Solution: f = a * 1 + (-b) * u + (b + c) * v
    -- Coeffs: f 0 = a, f 1 = b, f 2 = -2*b - c, f 3 = b + c
    let f : Poly k := fun n =>
      if n = 0 then a else if n = 1 then b else if n = 2 then -(2 : k) * b - c else if n = 3 then b + c else 0
    refine ⟨f, ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, ?_⟩
    · intro n hn
      dsimp only [f]
      have h0 : n ≠ 0 := by omega
      have h1 : n ≠ 1 := by omega
      have h2 : n ≠ 2 := by omega
      have h3 : n ≠ 3 := by omega
      simp [h0, h1, h2, h3]
    · simp [polyEval, finSum, f]; ring
    · simp [polyEval, finSum, f]
    · simp [polyEval, finSum, polyDeriv, f]
    · simp [polyEval, finSum, polyDeriv, f]; ring
    · intro f' ⟨⟨hdeg, heval⟩, hf0, hfd0, hfd1⟩
      have he0 : f' 0 = a := by
        dsimp only [polyEval, finSum] at hf0
        simpa using hf0
      have hed0 : f' 1 = b := by
        dsimp only [polyEval, finSum, polyDeriv] at hfd0
        simpa using hfd0
      have hsum : f' 1 + f' 2 + f' 3 = 0 := by
        dsimp only [polyEval, finSum] at heval
        simp at heval
        have h' : (f' 0 + f' 1 + f' 2 + f' 3) - f' 0 = f' 0 - f' 0 :=
          congrArg (fun x => x - f' 0) heval.symm
        calc
          f' 1 + f' 2 + f' 3 = (f' 0 + f' 1 + f' 2 + f' 3) - f' 0 := by ring
          _ = f' 0 - f' 0 := h'
          _ = 0 := by ring
      have hd1 : f' 1 + (2 : k) * f' 2 + (3 : k) * f' 3 = c := by
        dsimp only [polyEval, finSum, polyDeriv] at hfd1
        rw [hdeg 4 (by omega)] at hfd1
        push_cast at hfd1
        calc
          f' 1 + (2 : k) * f' 2 + (3 : k) * f' 3
              = (1 * f' 1 * 1 ^ 0 + 2 * f' 2 * 1 ^ 1 + 3 * f' 3 * 1 ^ 2 + 4 * 0 * 1 ^ 3) := by ring
          _ = c := hfd1
      have hf3 : f' 3 = b + c := by
        calc
          f' 3 = (f' 1 + (2 : k) * f' 2 + (3 : k) * f' 3) - (2 : k) * (f' 1 + f' 2 + f' 3) + f' 1 := by ring
          _ = c - (2 : k) * 0 + b := by rw [hd1, hsum, hed0]
          _ = b + c := by ring
      have hf2 : f' 2 = -(2 : k) * b - c := by
        calc
          f' 2 = (f' 1 + f' 2 + f' 3) - f' 1 - f' 3 := by ring
          _ = 0 - b - (b + c) := by rw [hsum, hed0, hf3]
          _ = -(2 : k) * b - c := by ring
      funext n
      dsimp only [f]
      match n with
      | 0 => simpa using he0
      | 1 => simpa using hed0
      | 2 => simpa using hf2
      | 3 => simpa using hf3
      | n + 4 => simp [hdeg (n + 4) (by omega)]

end OMA.S_mo_360061

theorem OMA.solution : type_of% @OMA.S_mo_360061.main :=
  ⟨OMA.S_mo_360061.part1_proof,
   OMA.S_mo_360061.part2_proof,
   OMA.S_mo_360061.part3_proof,
   OMA.S_mo_360061.part4_proof⟩
