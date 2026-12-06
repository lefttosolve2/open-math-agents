import OMAReductions.R_Green17_green_17_parts_ii_R2

/-!
证明 Ben Green 开放问题 17(ii) 归约步骤 `Green17.green_17.parts.ii.R2.H2`：
在随机平移与独立坐标抽样下，对所有包含中间层等差三元组的起始点进行删除，
利用精确双射与有限双计数得到期望密度下界，进而由平均原理取出满足条件的无三元组子集。
-/

-- Step Green17.green_17.parts.ii.R2.H2: hypothesis H2 of reduction Green17.green_17.parts.ii.R2
-- Credit: @zlutao663939-hub

namespace OMA.P_Green17_green_17_parts_ii_R2_H2

open Green17
open scoped Classical

/-- 由置换诱导的中间层方向向量 -/
private def dir {k : ℕ} (e : Equiv.Perm (Bool × Fin k)) : (Bool × Fin k) → ZMod 3 :=
  fun i => if (e i).1 then 1 else 0

/-- 仿射抽样映射：平移加上坐标拉回 -/
private def sampleMap {n k : ℕ} (ω : 𝔽₃ n × (Fin n → Bool × Fin k))
    (v : (Bool × Fin k) → ZMod 3) : 𝔽₃ n :=
  fun j => ω.1 j + v (ω.2 j)

/-- 允许公差为零的 `{0, 1}^n` 受限三项等差数列判定 -/
private def IsAllAP {n : ℕ} (A : Finset (𝔽₃ n)) (x y : 𝔽₃ n) : Prop :=
  (∀ j, y j = 0 ∨ y j = 1) ∧ x ∈ A ∧ x + y ∈ A ∧ x + 2 • y ∈ A

private lemma sampleMap_add {n k : ℕ} (ω : 𝔽₃ n × (Fin n → Bool × Fin k))
    (v w : (Bool × Fin k) → ZMod 3) :
    sampleMap ω (v + w) = sampleMap ω v + fun j => w (ω.2 j) := by
  funext j
  simp [sampleMap, add_assoc]

private lemma sampleMap_add_two_smul {n k : ℕ} (ω : 𝔽₃ n × (Fin n → Bool × Fin k))
    (v w : (Bool × Fin k) → ZMod 3) :
    sampleMap ω (v + 2 • w) = sampleMap ω v + 2 • fun j => w (ω.2 j) := by
  funext j
  simp [sampleMap, add_assoc]

/-- 允许零公差的受限等差三元组总数等于非零受限等差三元组数加上 `A.card` -/
private lemma card_allAP {n : ℕ} (A : Finset (𝔽₃ n)) :
    Fintype.card {p : 𝔽₃ n × 𝔽₃ n // IsAllAP A p.1 p.2} = numRestrictedAPs A + A.card := by
  let allSet : Finset (𝔽₃ n × 𝔽₃ n) := Finset.univ.filter fun p => IsAllAP A p.1 p.2
  let sPos : Finset (𝔽₃ n × 𝔽₃ n) := allSet.filter fun p => p.2 ≠ 0
  let sZero : Finset (𝔽₃ n × 𝔽₃ n) := allSet.filter fun p => p.2 = 0
  rw [Fintype.card_subtype]
  change allSet.card = numRestrictedAPs A + A.card
  have hunion : allSet = sPos ∪ sZero := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, sPos, sZero]
    by_cases h : p.2 = 0 <;> simp [h]
  have hdisj : Disjoint sPos sZero := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    exact (Finset.mem_filter.mp hp1).2 (Finset.mem_filter.mp hp2).2
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  congr 1
  · rw [numRestrictedAPs, Nat.card_eq_fintype_card, Fintype.card_subtype]
    congr 1
    ext ⟨x, y⟩
    simp [sPos, allSet, IsAllAP, IsRestrictedAP]
    tauto
  · have hzero : sZero = A.image (fun x : 𝔽₃ n => (x, (0 : 𝔽₃ n))) := by
      ext ⟨x, y⟩
      constructor
      · intro h
        have h1 := Finset.mem_filter.mp h
        have h2 := Finset.mem_filter.mp h1.1
        have hy : y = 0 := h1.2
        have hx : x ∈ A := h2.2.2.1
        exact Finset.mem_image.mpr ⟨x, hx, by simp [hy]⟩
      · intro h
        obtain ⟨a, ha, hab⟩ := Finset.mem_image.mp h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hab
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        exact ⟨fun _ => Or.inl rfl, ha, by simpa using ha, by simpa using ha⟩
    rw [hzero, Finset.card_image_of_injective]
    intro a b h
    exact (Prod.mk.inj h).1

/-- 固定模板点与方向时，命中受限三元组的抽样参数个数精确等于 `k^n * (numRestrictedAPs A + A.card)` -/
private lemma card_fiber_triple {n k : ℕ} (A : Finset (𝔽₃ n))
    (v : (Bool × Fin k) → ZMod 3) (e : Equiv.Perm (Bool × Fin k)) :
    (Finset.univ.filter fun ω : 𝔽₃ n × (Fin n → Bool × Fin k) =>
      sampleMap ω v ∈ A ∧ sampleMap ω (v + dir e) ∈ A ∧ sampleMap ω (v + 2 • dir e) ∈ A).card =
    k ^ n * (numRestrictedAPs A + A.card) := by
  rw [← card_allAP A]
  rw [← Fintype.card_subtype]
  have h01 : (0 : ZMod 3) ≠ 1 := by decide
  let eqv : {ω : 𝔽₃ n × (Fin n → Bool × Fin k) //
      sampleMap ω v ∈ A ∧ sampleMap ω (v + dir e) ∈ A ∧ sampleMap ω (v + 2 • dir e) ∈ A} ≃
      ({p : 𝔽₃ n × 𝔽₃ n // IsAllAP A p.1 p.2} × (Fin n → Fin k)) :=
    { toFun := fun ⟨⟨x₀, π⟩, hω⟩ =>
        (⟨(sampleMap (x₀, π) v, fun j => dir e (π j)), by
          refine ⟨fun j => ?_, hω.1, ?_, ?_⟩
          · dsimp [dir]
            split_ifs <;> simp
          · rw [← sampleMap_add]
            exact hω.2.1
          · rw [← sampleMap_add_two_smul]
            exact hω.2.2⟩,
         fun j => (e (π j)).2)
      invFun := fun ⟨⟨⟨x, y⟩, hxy⟩, r⟩ =>
        let π : Fin n → Bool × Fin k := fun j => e.symm (decide (y j = 1), r j)
        let x₀ : 𝔽₃ n := x - fun j => v (π j)
        ⟨(x₀, π), by
          have hdir : (fun j => dir e (π j)) = y := by
            funext j
            dsimp [π, dir]
            rw [e.apply_symm_apply]
            rcases hxy.1 j with h0 | h1
            · change y j = 0 at h0
              rw [h0]
              simp [h01]
            · change y j = 1 at h1
              rw [h1]
              simp
          have hev : sampleMap (x₀, π) v = x := by
            funext j
            dsimp [sampleMap, x₀]
            simp
          refine ⟨hev.symm ▸ hxy.2.1, ?_, ?_⟩
          · rw [sampleMap_add, hev, hdir]
            exact hxy.2.2.1
          · rw [sampleMap_add_two_smul, hev, hdir]
            exact hxy.2.2.2⟩
      left_inv := fun ⟨⟨x₀, π⟩, hω⟩ => by
        apply Subtype.ext
        have hπ : (fun j => e.symm (decide (dir e (π j) = 1), (e (π j)).2)) = π := by
          funext j
          have hb : decide (dir e (π j) = 1) = (e (π j)).1 := by
            dsimp [dir]
            by_cases hc : (e (π j)).1 = true <;> simp [hc, h01]
          rw [hb, Prod.mk.eta, e.symm_apply_apply]
        apply Prod.ext
        · funext j
          dsimp [sampleMap]
          rw [congrFun hπ j]
          simp
        · exact hπ
      right_inv := fun ⟨⟨⟨x, y⟩, hxy⟩, r⟩ => by
        apply Prod.ext
        · apply Subtype.ext
          apply Prod.ext
          · funext j
            dsimp [sampleMap]
            simp
          · funext j
            dsimp [dir]
            rw [e.apply_symm_apply]
            rcases hxy.1 j with h0 | h1
            · change y j = 0 at h0
              rw [h0]
              simp [h01]
            · change y j = 1 at h1
              rw [h1]
              simp
        · funext j
          simp }
  rw [Fintype.card_congr eqv, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, mul_comm]

end OMA.P_Green17_green_17_parts_ii_R2_H2

open OMA.P_Green17_green_17_parts_ii_R2_H2 Green17 in
theorem OMA.solution : OMA.R_Green17_green_17_parts_ii_R2.H2 := by
  classical
  intro n k hk A
  let X := (Bool × Fin k) → ZMod 3
  let Ω := 𝔽₃ n × (Fin n → Bool × Fin k)
  let S : Ω → Finset X := fun ω => Finset.univ.filter fun v => sampleMap ω v ∈ A
  let Triples : Ω → Equiv.Perm (Bool × Fin k) → Finset X := fun ω e =>
    Finset.univ.filter fun v =>
      sampleMap ω v ∈ A ∧ sampleMap ω (v + dir e) ∈ A ∧ sampleMap ω (v + 2 • dir e) ∈ A
  let Bad : Ω → Finset X := fun ω =>
    (Finset.univ : Finset (Equiv.Perm (Bool × Fin k))).biUnion (Triples ω)
  let B : Ω → Finset X := fun ω => S ω \ Bad ω
  -- 证明每个 B ω 均不含中间层等差三元组
  have hfree : ∀ (ω : Ω) (v : X) (e : Equiv.Perm (Bool × Fin k)),
      ¬ (v ∈ B ω ∧ v + dir e ∈ B ω ∧ v + 2 • dir e ∈ B ω) := by
    rintro ω v e ⟨hv, hv1, hv2⟩
    have hvS : sampleMap ω v ∈ A := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv).1).2
    have hv1S : sampleMap ω (v + dir e) ∈ A := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv1).1).2
    have hv2S : sampleMap ω (v + 2 • dir e) ∈ A := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hv2).1).2
    have hvBad : v ∈ Bad ω :=
      Finset.mem_biUnion.mpr ⟨e, Finset.mem_univ e,
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, hvS, hv1S, hv2S⟩⟩
    exact (Finset.mem_sdiff.mp hv).2 hvBad
  -- 证明基数公式
  have hcardX : Fintype.card X = 3 ^ (2 * k) := by
    simp [X, ZMod.card, Fintype.card_prod]
  have hcardPi : Fintype.card (Fin n → Bool × Fin k) = (2 * k) ^ n := by
    simp [Fintype.card_prod]
  have hcardΩ : Fintype.card Ω = 3 ^ n * (2 * k) ^ n := by
    simp [Ω, Fintype.card_prod, hcardPi, ZMod.card]
  -- 逐点删除上界：|S ω| ≤ |B ω| + ∑ e, |Triples ω e|
  have hpoint : ∀ ω : Ω, (S ω).card ≤ (B ω).card + ∑ e : Equiv.Perm (Bool × Fin k), (Triples ω e).card := by
    intro ω
    have hsub : S ω ⊆ B ω ∪ Bad ω := by
      intro v hv
      by_cases h : v ∈ Bad ω
      · exact Finset.mem_union_right _ h
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hv, h⟩)
    calc
      (S ω).card ≤ (B ω ∪ Bad ω).card := Finset.card_le_card hsub
      _ ≤ (B ω).card + (Bad ω).card := Finset.card_union_le _ _
      _ ≤ (B ω).card + ∑ e : Equiv.Perm (Bool × Fin k), (Triples ω e).card :=
        Nat.add_le_add_left Finset.card_biUnion_le _
  -- 计算 ∑ ω, |S ω| = 3^(2k) * (2k)^n * |A|
  have hsumS : ∑ ω : Ω, (S ω).card = 3 ^ (2 * k) * (2 * k) ^ n * A.card := by
    calc
      ∑ ω : Ω, (S ω).card
          = ∑ ω : Ω, ∑ v : X, if sampleMap ω v ∈ A then 1 else 0 := by
              congr 1; ext ω; dsimp [S]; rw [Finset.card_filter]
      _ = ∑ v : X, ∑ ω : Ω, if sampleMap ω v ∈ A then 1 else 0 := Finset.sum_comm
      _ = ∑ v : X, ∑ π : Fin n → Bool × Fin k, ∑ x₀ : 𝔽₃ n,
            if sampleMap (x₀, π) v ∈ A then 1 else 0 := by
              congr 1; ext v
              rw [Fintype.sum_prod_type]
              exact Finset.sum_comm
      _ = ∑ v : X, ∑ π : Fin n → Bool × Fin k, A.card := by
              congr 1; ext v; congr 1; ext π
              have hshift : (∑ x₀ : 𝔽₃ n, if sampleMap (x₀, π) v ∈ A then 1 else 0) =
                  ∑ x : 𝔽₃ n, if x ∈ A then 1 else 0 :=
                Equiv.sum_comp (Equiv.addRight (fun j => v (π j))) (fun x => if x ∈ A then 1 else 0)
              rw [hshift]
              simp
      _ = 3 ^ (2 * k) * (2 * k) ^ n * A.card := by
              simp [Finset.sum_const, Finset.card_univ, hcardX, hcardPi, mul_assoc]
  -- 计算 ∑ ω, ∑ e, |Triples ω e| = |Perm| * 3^(2k) * k^n * (numRestrictedAPs A + |A|)
  let P : ℕ := Fintype.card (Equiv.Perm (Bool × Fin k))
  let R : ℕ := numRestrictedAPs A + A.card
  have hsumT : ∑ ω : Ω, ∑ e : Equiv.Perm (Bool × Fin k), (Triples ω e).card =
      P * 3 ^ (2 * k) * k ^ n * R := by
    calc
      ∑ ω : Ω, ∑ e : Equiv.Perm (Bool × Fin k), (Triples ω e).card
          = ∑ e : Equiv.Perm (Bool × Fin k), ∑ ω : Ω, (Triples ω e).card := Finset.sum_comm
      _ = ∑ e : Equiv.Perm (Bool × Fin k), ∑ ω : Ω, ∑ v : X,
            if sampleMap ω v ∈ A ∧ sampleMap ω (v + dir e) ∈ A ∧ sampleMap ω (v + 2 • dir e) ∈ A
            then 1 else 0 := by
              congr 1; ext e; congr 1; ext ω; dsimp [Triples]; rw [Finset.card_filter]
      _ = ∑ e : Equiv.Perm (Bool × Fin k), ∑ v : X, ∑ ω : Ω,
            if sampleMap ω v ∈ A ∧ sampleMap ω (v + dir e) ∈ A ∧ sampleMap ω (v + 2 • dir e) ∈ A
            then 1 else 0 := by
              congr 1; ext e; exact Finset.sum_comm
      _ = ∑ e : Equiv.Perm (Bool × Fin k), ∑ v : X, k ^ n * R := by
              congr 1; ext e; congr 1; ext v
              rw [← Finset.card_filter]
              exact card_fiber_triple A v e
      _ = P * 3 ^ (2 * k) * k ^ n * R := by
              simp [P, Finset.sum_const, Finset.card_univ, hcardX, mul_assoc]
  -- 整理整数总和不等式并由平均原理取出 ω
  have hsum_nat :
      ∑ _ω : Ω, (2 ^ n * 3 ^ (2 * k) * A.card) ≤
      ∑ ω : Ω, (6 ^ n * (B ω).card + 3 ^ (2 * k) * P * R) := by
    have h1 : ∑ ω : Ω, (S ω).card ≤
        (∑ ω : Ω, (B ω).card) + ∑ ω : Ω, ∑ e : Equiv.Perm (Bool × Fin k), (Triples ω e).card := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun ω _ => hpoint ω
    have h2 : 6 ^ n * (∑ ω : Ω, (S ω).card) ≤
        6 ^ n * (∑ ω : Ω, (B ω).card) +
        6 ^ n * (∑ ω : Ω, ∑ e : Equiv.Perm (Bool × Fin k), (Triples ω e).card) := by
      rw [← Nat.mul_add]
      exact Nat.mul_le_mul_left (6 ^ n) h1
    rw [hsumS, hsumT] at h2
    have h6 : (6 : ℕ) ^ n = 2 ^ n * 3 ^ n := by
      rw [show (6 : ℕ) = 2 * 3 by decide, mul_pow]
    have h2k : (2 * k) ^ n = 2 ^ n * k ^ n := mul_pow 2 k n
    have hlhs : ∑ _ω : Ω, (2 ^ n * 3 ^ (2 * k) * A.card) =
        6 ^ n * (3 ^ (2 * k) * (2 * k) ^ n * A.card) := by
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, hcardΩ, h6]
      ring
    have hrhs : ∑ ω : Ω, (6 ^ n * (B ω).card + 3 ^ (2 * k) * P * R) =
        6 ^ n * (∑ ω : Ω, (B ω).card) + 6 ^ n * (P * 3 ^ (2 * k) * k ^ n * R) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        smul_eq_mul, hcardΩ, h6, h2k]
      ring
    rw [hlhs, hrhs]
    exact h2
  have hneΩ : (Finset.univ : Finset Ω).Nonempty := by
    have hpos : 0 < Fintype.card Ω := by
      rw [hcardΩ]
      positivity
    exact Finset.univ_nonempty_iff.mpr (Fintype.card_pos_iff.mp hpos)
  have hex : ∃ ω : Ω, 2 ^ n * 3 ^ (2 * k) * A.card ≤
      6 ^ n * (B ω).card + 3 ^ (2 * k) * P * R := by
    by_contra hnone
    push Not at hnone
    have hlt : ∑ _ω : Ω, (2 ^ n * 3 ^ (2 * k) * A.card) >
        ∑ ω : Ω, (6 ^ n * (B ω).card + 3 ^ (2 * k) * P * R) :=
      Finset.sum_lt_sum_of_nonempty hneΩ fun ω _ => hnone ω
    omega
  obtain ⟨ω, hω⟩ := hex
  refine ⟨B ω, hfree ω, ?_⟩
  -- 将整数不等式转为实数并除以 3^(2k) * 6^n
  have hωR : (2 : ℝ) ^ n * (3 : ℝ) ^ (2 * k) * (A.card : ℝ) ≤
      (6 : ℝ) ^ n * ((B ω).card : ℝ) +
        (3 : ℝ) ^ (2 * k) * (P : ℝ) * ((numRestrictedAPs A : ℝ) + (A.card : ℝ)) := by
    have hcast : ((2 ^ n * 3 ^ (2 * k) * A.card : ℕ) : ℝ) ≤
        ((6 ^ n * (B ω).card + 3 ^ (2 * k) * P * R : ℕ) : ℝ) := by exact_mod_cast hω
    simpa [R, Nat.cast_add, Nat.cast_mul, Nat.cast_pow] using hcast
  have hden_pos : (0 : ℝ) < (3 : ℝ) ^ (2 * k) * (6 : ℝ) ^ n := by positivity
  have hdiv := div_le_div_of_nonneg_right hωR (le_of_lt hden_pos)
  have h6R : (6 : ℝ) ^ n = (2 : ℝ) ^ n * (3 : ℝ) ^ n := by
    rw [show (6 : ℝ) = 2 * 3 by norm_num, mul_pow]
  have h3pos : (3 : ℝ) ^ (2 * k) ≠ 0 := by positivity
  have h3npos : (3 : ℝ) ^ n ≠ 0 := by positivity
  have h2npos : (2 : ℝ) ^ n ≠ 0 := by positivity
  have h6npos : (6 : ℝ) ^ n ≠ 0 := by positivity
  have hL : ((2 : ℝ) ^ n * (3 : ℝ) ^ (2 * k) * (A.card : ℝ)) / ((3 : ℝ) ^ (2 * k) * (6 : ℝ) ^ n) =
      (A.card : ℝ) / (3 : ℝ) ^ n := by
    rw [h6R]
    field_simp
  have hR : ((6 : ℝ) ^ n * ((B ω).card : ℝ) +
        (3 : ℝ) ^ (2 * k) * (P : ℝ) * ((numRestrictedAPs A : ℝ) + (A.card : ℝ))) /
        ((3 : ℝ) ^ (2 * k) * (6 : ℝ) ^ n) =
      ((B ω).card : ℝ) / (3 : ℝ) ^ (2 * k) +
        (P : ℝ) * (((numRestrictedAPs A : ℝ) + (A.card : ℝ)) / (6 : ℝ) ^ n) := by
    field_simp
  rw [hL, hR] at hdiv
  simpa [P] using hdiv
