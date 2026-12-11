import OMAStatements.S_mo_220093

namespace OMA.R_mo_220093_R1

open OMA.S_mo_220093 Filter
open scoped Topology

private abbrev matrix {n : ℕ} (g : IntegerMatrices n) : Matrix (Fin n) (Fin n) ℤ := ↑g

private def ball {n : ℕ} (G : Subgroup (IntegerMatrices n)) (b : ℕ) : Set G :=
  {g | ∀ i j : Fin n, |matrix g.val i j| ≤ (b : ℤ)}

private theorem finiteBall {n : ℕ} (G : Subgroup (IntegerMatrices n)) (b : ℕ) :
    Finite (ball G b) := by
  let f (g : ball G b) (i j : Fin n) : Set.Icc (-(b : ℤ)) (b : ℤ) :=
    ⟨matrix g.val.val i j, abs_le.mp (g.property i j)⟩
  refine Finite.of_injective f ?_
  intro x y h
  apply Subtype.ext
  apply Subtype.ext
  apply Units.val_injective
  ext i j
  exact congrArg Subtype.val (congrFun (congrFun h i) j)

private theorem countPositive {n : ℕ} (G : Subgroup (IntegerMatrices n))
    {b : ℕ} (hb : 1 ≤ b) : 0 < matrixCount G b := by
  classical
  let hfinite := finiteBall G b
  have h1 (i j : Fin n) : |matrix (1 : IntegerMatrices n) i j| ≤ (b : ℤ) := by
    change |(1 : Matrix (Fin n) (Fin n) ℤ) i j| ≤ (b : ℤ)
    rw [Matrix.one_apply]
    split <;> simp_all
  have : Nonempty (ball G b) := ⟨⟨1, h1⟩⟩
  exact Nat.card_pos (α := ball G b)

private theorem matrixMulBound {n b d : ℕ} (x y : IntegerMatrices n)
    (hx : ∀ i j, |matrix x i j| ≤ (b : ℤ))
    (hy : ∀ i j, |matrix y i j| ≤ (d : ℤ)) (i j : Fin n) :
    |matrix (x * y) i j| ≤ ((n * d * b : ℕ) : ℤ) := by
  change |(matrix x * matrix y) i j| ≤ _
  rw [Matrix.mul_apply]
  calc
    |∑ k : Fin n, matrix x i k * matrix y k j| ≤
        ∑ k : Fin n, |matrix x i k * matrix y k j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin n, (d : ℤ) * (b : ℤ) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul, mul_comm (d : ℤ)]
      exact mul_le_mul (hx i k) (hy k j) (abs_nonneg _) (by positivity)
    _ = _ := by simp [mul_assoc]

private theorem finiteIndexCounts {n : ℕ} (G : Subgroup (IntegerMatrices n))
    (S : Subgroup G) [S.FiniteIndex] :
    ∃ C D : ℕ, 1 ≤ C ∧ 1 ≤ D ∧ ∀ b : ℕ,
      matrixCount (S.map G.subtype) b ≤ matrixCount G b ∧
      matrixCount G b ≤ D * matrixCount (S.map G.subtype) (C * b) := by
  classical
  let K := S.map G.subtype
  let Q := G ⧸ S
  let rep (q : Q) : G := q.out
  obtain ⟨d, hd⟩ := (Set.finite_range
    (fun v : Q × Fin n × Fin n => (matrix ((rep v.1)⁻¹).val v.2.1 v.2.2).natAbs)).bddAbove
  have hbRep (q : Q) (i j : Fin n) : |matrix ((rep q)⁻¹).val i j| ≤ (d : ℤ) := by
    have h := hd (Set.mem_range_self (q, i, j))
    simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr h)
  let C := n * d + 1
  refine ⟨C, Nat.card Q, by dsimp [C]; omega, Nat.card_pos, ?_⟩
  intro b
  let hfiniteG := finiteBall G b
  let hfiniteK := finiteBall K (C * b)
  constructor
  · let f (g : ball K b) : ball G b :=
      ⟨⟨g.val.val, Subgroup.map_subtype_le S g.val.property⟩, g.property⟩
    have h : Nat.card (ball K b) ≤ Nat.card (ball G b) :=
      Nat.card_le_card_of_injective f (fun x y h => by
        apply Subtype.ext
        apply Subtype.ext
        exact congrArg (fun z : ball G b => z.val.val) h)
    exact h
  · let q (g : ball G b) : Q := QuotientGroup.mk g.val
    have hs (g : ball G b) : (rep (q g))⁻¹ * g.val ∈ S :=
      QuotientGroup.eq.mp (Quotient.out_eq (q g))
    let f (g : ball G b) : Q × ball K (C * b) := (q g,
      ⟨⟨((rep (q g))⁻¹ * g.val).val, ⟨_, hs g, rfl⟩⟩, fun i j =>
        (matrixMulBound _ _ (hbRep (q g)) g.property i j).trans (by
          apply Int.ofNat_le.mpr
          calc
            n * b * d = (n * d) * b := by ac_rfl
            _ ≤ C * b := Nat.mul_le_mul_right b (Nat.le_succ _))⟩)
    have hinj : Function.Injective f := by
      intro x y h
      have hq : q x = q y := congrArg Prod.fst h
      have hs' : (rep (q x))⁻¹ * x.val = (rep (q y))⁻¹ * y.val :=
        Subtype.ext (congrArg (fun z : Q × ball K (C * b) => z.2.val.val) h)
      rw [← hq] at hs'
      exact Subtype.ext (mul_left_cancel hs')
    simpa only [Nat.card_prod, Nat.card_coe_set_eq, matrixCount, ball, K] using
      (Nat.card_le_card_of_injective f hinj)

private def exponentExists {n : ℕ} (G : Subgroup (IntegerMatrices n)) : Prop :=
  ∃ a : ℝ, Tendsto (fun b : ℕ => Real.log (matrixCount G b : ℝ) / Real.log (b : ℝ)) atTop (𝓝 a)

private theorem ofFiniteIndex {n : ℕ} (G : Subgroup (IntegerMatrices n))
    (S : Subgroup G) [S.FiniteIndex] (h : exponentExists (S.map G.subtype)) :
    exponentExists G := by
  obtain ⟨C, D, hC, hD, hcount⟩ := finiteIndexCounts G S
  let K := S.map G.subtype
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_⟩
  have hscale : Tendsto (fun b : ℕ => C * b) atTop atTop :=
    tendsto_atTop_mono (fun b => by simpa using Nat.mul_le_mul_right b hC) tendsto_id
  have hlog : Tendsto (fun b : ℕ => Real.log (b : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have cdiv (c : ℝ) : Tendsto (fun b : ℕ => c / Real.log (b : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  have hCpos : (0 : ℝ) < C := by exact_mod_cast (show 0 < C by omega)
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hscaleRatio : Tendsto (fun b : ℕ => Real.log ((C * b : ℕ) : ℝ) /
      Real.log (b : ℝ)) atTop (𝓝 1) := by
    have hconst : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
    have hh := (cdiv (Real.log (C : ℝ))).add hconst
    simp only [zero_add] at hh
    apply hh.congr' (eventually_atTop.2 ⟨2, fun b hb => ?_⟩)
    have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    rw [Nat.cast_mul, Real.log_mul hCpos.ne' (by positivity), add_div,
      div_self (Real.log_pos hb').ne']
  have upper : Tendsto (fun b : ℕ => (Real.log (D : ℝ) +
      Real.log (matrixCount K (C * b) : ℝ)) / Real.log (b : ℝ)) atTop (𝓝 a) := by
    have hh := (cdiv (Real.log (D : ℝ))).add ((ha.comp hscale).mul hscaleRatio)
    simp only [mul_one, zero_add] at hh
    apply hh.congr' (eventually_atTop.2 ⟨2, fun b hb => ?_⟩)
    have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    have hCb : (1 : ℝ) < ((C * b : ℕ) : ℝ) := by
      rw [Nat.cast_mul]
      have hC' : (1 : ℝ) ≤ C := by exact_mod_cast hC
      nlinarith
    change Real.log (D : ℝ) / Real.log (b : ℝ) +
      (Real.log (matrixCount K (C * b) : ℝ) / Real.log ((C * b : ℕ) : ℝ)) *
        (Real.log ((C * b : ℕ) : ℝ) / Real.log (b : ℝ)) = _
    rw [add_div, div_mul_div_cancel₀ (Real.log_pos hCb).ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ha upper ?_ ?_
  · refine eventually_atTop.2 ⟨2, fun b hb => ?_⟩
    have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    apply div_le_div_of_nonneg_right _ (Real.log_pos hb').le
    exact Real.log_le_log (by exact_mod_cast countPositive K (by omega : 1 ≤ b))
      (by exact_mod_cast (hcount b).1)
  · refine eventually_atTop.2 ⟨2, fun b hb => ?_⟩
    have hb' : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
    have hCb : 1 ≤ C * b := le_trans (by omega : 1 ≤ b) (by simpa using Nat.mul_le_mul_right b hC)
    apply div_le_div_of_nonneg_right _ (Real.log_pos hb').le
    rw [← Real.log_mul hDpos.ne' (by exact_mod_cast (countPositive K hCb).ne')]
    exact Real.log_le_log (by exact_mod_cast countPositive G (by omega : 1 ≤ b))
      (by exact_mod_cast (hcount b).2)

private def modThree (n : ℕ) : IntegerMatrices n →*
    Matrix.GeneralLinearGroup (Fin n) (ZMod 3) :=
  Matrix.GeneralLinearGroup.map (Int.castRingHom (ZMod 3))

/-- Solvable subgroups of the level-three principal congruence group have a height exponent. -/
def H1 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ G : Subgroup (IntegerMatrices n), G.FG →
    G ≤ (modThree n).ker → Group.IsSolvable G → exponentExists G

/-- The same limit exists for level-three groups with no solvable subgroup of finite index. -/
def H2 : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ G : Subgroup (IntegerMatrices n), G.FG →
    G ≤ (modThree n).ker →
    (¬ ∃ S : Subgroup G, S.FiniteIndex ∧ Group.IsSolvable S) → exponentExists G

theorem main : H1 → H2 → type_of% @OMA.S_mo_220093.main := by
  intro h1 h2 n hn G hG
  let hfgG : Group.FG G := (Group.fg_iff_subgroup_fg G).mpr hG
  let hfiniteMod : Finite (Matrix.GeneralLinearGroup (Fin n) (ZMod 3)) :=
    Finite.of_injective Units.val Units.val_injective
  let L := ((modThree n).comp G.subtype).ker
  let K := L.map G.subtype
  have hK : K ≤ (modThree n).ker := by
    rintro x ⟨y, hy, rfl⟩
    exact hy
  let eL := L.equivMapOfInjective G.subtype Subtype.coe_injective
  have hKfg : K.FG := (Group.fg_iff_subgroup_fg K).mp
    (Group.fg_of_surjective (f := eL.toMonoidHom) eL.surjective)
  apply ofFiniteIndex G L
  by_cases h : ∃ S : Subgroup K, S.FiniteIndex ∧ Group.IsSolvable S
  · obtain ⟨S, hi, hs⟩ := h
    let hindex := hi
    let hfgK : Group.FG K := (Group.fg_iff_subgroup_fg K).mpr hKfg
    let hsolvable := hs
    let T := S.map K.subtype
    let e := S.equivMapOfInjective K.subtype Subtype.coe_injective
    have hf : T.FG := (Group.fg_iff_subgroup_fg T).mp
      (Group.fg_of_surjective (f := e.toMonoidHom) e.surjective)
    have hT : T ≤ (modThree n).ker := fun _ hx => hK (Subgroup.map_subtype_le S hx)
    have hsT : Group.IsSolvable T :=
      Group.isSolvable_of_surjective (f := e.toMonoidHom) e.surjective
    exact ofFiniteIndex K S (h1 n hn T hf hT hsT)
  · exact h2 n hn K hKfg hK h

end OMA.R_mo_220093_R1
