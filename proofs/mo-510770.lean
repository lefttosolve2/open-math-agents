import OMAStatements.S_mo_510770
import Mathlib

namespace OMA.P510770

open MeasureTheory ProbabilityTheory Set Filter OMA.S_mo_510770
open scoped ENNReal BigOperators

/-! ### Section 1: Primal/Dual Bond Percolation Model & Symmetries -/

local instance : IsProbabilityMeasure coin := by unfold coin; infer_instance

private lemma coin_singleton (b : Bool) : coin {b} = (2 : ℝ≥0∞)⁻¹ := by
  unfold coin
  rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  simp [PMF.uniformOfFintype]

private lemma coin_map_not : coin.map Bool.not = coin := by
  classical
  ext s hs
  rw [Measure.map_apply (measurable_of_finite Bool.not) hs]
  have h1 : coin (Bool.not ⁻¹' s) = ∑ b ∈ Finset.univ.filter (fun b : Bool => (!b) ∈ s), coin {b} := by
    conv_lhs => rw [show Bool.not ⁻¹' s =
      ⋃ b ∈ Finset.univ.filter (fun b : Bool => (!b) ∈ s), ({b} : Set Bool) by ext b; simp]
    rw [MeasureTheory.measure_biUnion_finset
      (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy) (fun x _ => measurableSet_singleton x)]
  have h2 : coin s = ∑ b ∈ Finset.univ.filter (fun b : Bool => b ∈ s), coin {b} := by
    conv_lhs => rw [show s = ⋃ b ∈ Finset.univ.filter (fun b : Bool => b ∈ s), ({b} : Set Bool) by
      ext b; simp]
    rw [MeasureTheory.measure_biUnion_finset
      (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy) (fun x _ => measurableSet_singleton x)]
  rw [h1, h2]
  simp_rw [coin_singleton]
  rw [Finset.sum_const, Finset.sum_const]
  congr 1
  refine Finset.card_bij (fun b _ => !b) ?_ ?_ ?_
  · intro b hb; simp_all
  · intro a _ b _ h; cases a <;> cases b <;> simp_all
  · intro b hb; exact ⟨!b, by simp_all, Bool.not_not b⟩

private abbrev Bond := Bool × (ℤ × ℤ)
private abbrev Config := Bond → Bool

private noncomputable def P : Measure Config := Measure.infinitePi (fun _ : Bond => coin)

local instance : IsProbabilityMeasure P := by unfold P; infer_instance

private def bondToSq : Bond ≃ ℤ × ℤ where
  toFun
    | (false, (u, v)) => (u + v, u - v)
    | (true, (u, v)) => (u + v, u - v - 1)
  invFun p :=
    if (p.1 + p.2) % 2 = 0 then (false, ((p.1 + p.2) / 2, (p.1 - p.2) / 2))
    else (true, ((p.1 + p.2 + 1) / 2, (p.1 - p.2 - 1) / 2))
  left_inv := by
    rintro ⟨(_ | _), u, v⟩
    · have h : (u + v + (u - v)) % 2 = 0 := by omega
      simp only [h, ↓reduceIte, Prod.mk.injEq, true_and]; constructor <;> omega
    · have h : (u + v + (u - v - 1)) % 2 ≠ 0 := by omega
      simp only [h, ↓reduceIte, Prod.mk.injEq, true_and]; constructor <;> omega
  right_inv := by
    rintro ⟨i, j⟩; dsimp only; split_ifs with h <;> ext <;> dsimp only <;> omega

private def toConfig (ω : ℤ × ℤ → Bool) : Config :=
  fun b => if b.1 then !(ω (bondToSq b)) else ω (bondToSq b)

private lemma measurePreserving_perm {α β : Type*} (e : α ≃ β) :
    MeasurePreserving (fun (ω : β → Bool) (a : α) => ω (e a))
      (Measure.infinitePi (fun _ : β => coin))
      (Measure.infinitePi (fun _ : α => coin)) := by
  have hm : Measurable (fun (ω : β → Bool) (a : α) => ω (e a)) :=
    measurable_pi_lambda _ fun a => measurable_pi_apply (e a)
  refine ⟨hm, ?_⟩
  have h1 := Measure.infinitePi_map_piCongrLeft (fun _ : β => coin) e
  have h2 : (fun (ω : β → Bool) (a : α) => ω (e a)) =
      (MeasurableEquiv.piCongrLeft (fun _ : β => Bool) e).symm := by
    ext ω a
    change ω (e a) = (Equiv.piCongrLeft (fun _ : β => Bool) e).symm ω a
    simp [Equiv.piCongrLeft]
  rw [h2]
  exact ((MeasurableEquiv.map_apply_eq_iff_map_symm_apply_eq _).mp h1).symm

private lemma measurePreserving_flip {α : Type*} (flip : α → Bool) :
    MeasurePreserving (fun (ω : α → Bool) (a : α) => if flip a then !(ω a) else ω a)
      (Measure.infinitePi (fun _ : α => coin))
      (Measure.infinitePi (fun _ : α => coin)) := by
  let g : α → Bool → Bool := fun a x => if flip a then !x else x
  have hf : ∀ a : α, Measurable (g a) := fun a => measurable_of_finite (g a)
  refine ⟨measurable_pi_lambda _ fun a => (hf a).comp (measurable_pi_apply a), ?_⟩
  change (Measure.infinitePi (fun _ : α => coin)).map (fun ω a => g a (ω a)) = _
  rw [Measure.infinitePi_map_pi (μ := fun _ : α => coin) hf]
  congr 1; funext a; dsimp [g]
  cases flip a
  · simp
  · simpa using coin_map_not

private lemma measurePreserving_toConfig :
    MeasurePreserving toConfig (Measure.infinitePi (fun _ : ℤ × ℤ => coin)) P := by
  have h : toConfig =
      (fun (ω : Bond → Bool) (b : Bond) => if b.1 then !(ω b) else ω b) ∘
      (fun (ω : ℤ × ℤ → Bool) (b : Bond) => ω (bondToSq b)) := rfl
  rw [h]
  exact (measurePreserving_flip Prod.fst).comp (measurePreserving_perm bondToSq)

private def shiftBond (s : ℤ × ℤ) : Bond ≃ Bond where
  toFun b := (b.1, (b.2.1 + s.1, b.2.2 + s.2))
  invFun b := (b.1, (b.2.1 - s.1, b.2.2 - s.2))
  left_inv b := by rcases b with ⟨t, u, v⟩; simp
  right_inv b := by rcases b with ⟨t, u, v⟩; simp

private def shiftConfig (s : ℤ × ℤ) (ω : Config) : Config := fun b => ω (shiftBond s b)

private lemma measurePreserving_shiftConfig (s : ℤ × ℤ) : MeasurePreserving (shiftConfig s) P P :=
  measurePreserving_perm (shiftBond s)

/-- 90-degree CCW rotation about `(0, 0)`: `(u, v) ↦ (-v, u)`. -/
private def rotVert (p : ℤ × ℤ) : ℤ × ℤ := (-p.2, p.1)

private def rotBond : Bond ≃ Bond where
  toFun
    | (false, (u, v)) => (true, (-v, u))
    | (true, (u, v)) => (false, (-v - 1, u))
  invFun
    | (true, (u, v)) => (false, (v, -u))
    | (false, (u, v)) => (true, (v, -u - 1))
  left_inv := by rintro ⟨(_ | _), u, v⟩ <;> simp
  right_inv := by rintro ⟨(_ | _), u, v⟩ <;> simp

private def rotConfig (ω : Config) : Config := fun b => ω (rotBond b)

private lemma measurePreserving_rotConfig : MeasurePreserving rotConfig P P :=
  measurePreserving_perm rotBond

/-- 90-degree CCW rotation about `(1/2, 1/2)`: `(u, v) ↦ (1 - v, u)` (maps `[-R+1, R]²` to itself!). -/
private def rotHalfVert (p : ℤ × ℤ) : ℤ × ℤ := (1 - p.2, p.1)

private def rotHalfBond : Bond ≃ Bond where
  toFun
    | (false, (u, v)) => (true, (1 - v, u))
    | (true, (u, v)) => (false, (-v, u))
  invFun
    | (true, (u, v)) => (false, (v, 1 - u))
    | (false, (u, v)) => (true, (v, -u))
  left_inv := by rintro ⟨(_ | _), u, v⟩ <;> simp
  right_inv := by rintro ⟨(_ | _), u, v⟩ <;> simp

private def rotHalfConfig (ω : Config) : Config := fun b => ω (rotHalfBond b)

private lemma measurePreserving_rotHalfConfig : MeasurePreserving rotHalfConfig P P :=
  measurePreserving_perm rotHalfBond

private def dualBond : Bond ≃ Bond where
  toFun
    | (false, (u, v)) => (true, (u + 1, v))
    | (true, (u, v)) => (false, (u, v + 1))
  invFun
    | (true, (u, v)) => (false, (u - 1, v))
    | (false, (u, v)) => (true, (u, v - 1))
  left_inv := by rintro ⟨(_ | _), u, v⟩ <;> simp
  right_inv := by rintro ⟨(_ | _), u, v⟩ <;> simp

private def dualConfig (ω : Config) : Config := fun b => !(ω (dualBond b))

private lemma measurePreserving_dualConfig : MeasurePreserving dualConfig P P := by
  have h : dualConfig =
      (fun (ω : Config) (b : Bond) => if (fun _ => true) b then !(ω b) else ω b) ∘
      (fun (ω : Config) (b : Bond) => ω (dualBond b)) := by ext ω b; simp [dualConfig]
  rw [h]
  exact (measurePreserving_flip (fun _ => true)).comp (measurePreserving_perm dualBond)

/-! ### Section 2: Cylinders, Ergodicity, Finite Energy, Harris-FKG -/

private lemma measurableSet_cylinder_bool {α : Type*} (I : Finset α) (S : Set (↥I → Bool)) :
    MeasurableSet (cylinder (α := fun _ : α => Bool) I S) :=
  MeasurableSet.of_mem_measurableCylinders
    (cylinder_mem_measurableCylinders (α := fun _ : α => Bool) I S .of_discrete)

private lemma pi_count_bool {α : Type*} [DecidableEq α] (K : Finset α) (A : Set (↥K → Bool)) :
    Measure.pi (fun _ : K => coin) A = (A.ncard : ℝ≥0∞) * ((2 : ℝ≥0∞)⁻¹) ^ K.card := by
  classical
  have hA : A = ⋃ x ∈ Finset.univ.filter (fun x : ↥K → Bool => x ∈ A), ({x} : Set (↥K → Bool)) := by
    ext x; simp
  conv_lhs => rw [hA]
  rw [MeasureTheory.measure_biUnion_finset
    (fun x _ y _ hxy => Set.disjoint_singleton.mpr hxy) (fun _ _ => measurableSet_singleton _)]
  have hpt : ∀ x : ↥K → Bool,
      Measure.pi (fun _ : K => coin) ({x} : Set (↥K → Bool)) = ((2 : ℝ≥0∞)⁻¹) ^ K.card := by
    intro x
    have : ({x} : Set (↥K → Bool)) = Set.univ.pi (fun k => ({x k} : Set Bool)) := by
      ext y; simp [funext_iff]
    rw [this, Measure.pi_pi]; simp [coin_singleton]
  simp_rw [hpt, Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [← Set.ncard_coe_finset (Finset.univ.filter (fun x : ↥K → Bool => x ∈ A))]
  congr 1; ext x; simp

private lemma exists_cylinder_approx {A : Set Config} (hA : MeasurableSet A) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ C ∈ measurableCylinders (fun _ : Bond => Bool),
      P (symmDiff A C) ≤ ε := by
  induction A, hA using MeasurableSpace.induction_on_inter
      generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders with
  | empty => intro ε _; exact ⟨∅, empty_mem_measurableCylinders _, by simp⟩
  | basic s hs => intro ε _; exact ⟨s, hs, by simp⟩
  | compl s _ ih =>
    intro ε hε
    obtain ⟨C, hC, hle⟩ := ih ε hε
    have hCc : Cᶜ ∈ measurableCylinders (fun _ : Bond => Bool) := by
      obtain ⟨I, S, hS, rfl⟩ := (mem_measurableCylinders C).mp hC
      have heq : (cylinder (α := fun _ : Bond => Bool) I S)ᶜ =
          cylinder (α := fun _ : Bond => Bool) I Sᶜ := by ext ω; simp [cylinder]
      rw [heq]
      exact cylinder_mem_measurableCylinders (α := fun _ : Bond => Bool) I Sᶜ hS.compl
    have hsd : symmDiff sᶜ Cᶜ = symmDiff s C := by ext x; simp [symmDiff]; tauto
    exact ⟨Cᶜ, hCc, by rwa [hsd]⟩
  | iUnion f hdisj hmf ih =>
    intro ε hε
    have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.div_pos hε.ne' (by norm_num)
    let tail (N : ℕ) : Set Config := ⋃ n, f (n + N)
    have htail_anti : Antitone tail := by
      intro m n hmn x hx
      obtain ⟨k, hk⟩ := mem_iUnion.mp hx
      refine mem_iUnion.mpr ⟨k + (n - m), ?_⟩
      have : k + (n - m) + m = k + n := by omega
      rwa [this]
    have htail_inter : (⋂ N, tail N) = ∅ := by
      ext x; simp only [mem_iInter, mem_empty_iff_false, iff_false]
      intro hx
      obtain ⟨n₀, hn₀⟩ := mem_iUnion.mp (hx 0)
      rw [add_zero] at hn₀
      obtain ⟨k, hk⟩ := mem_iUnion.mp (hx (n₀ + 1))
      exact Set.disjoint_left.mp (hdisj (by omega : n₀ ≠ k + (n₀ + 1))) hn₀ hk
    have htail_tend : Tendsto (fun N => P (tail N)) atTop (nhds 0) := by
      have h := tendsto_measure_iInter_atTop (μ := P)
        (fun N => (MeasurableSet.iUnion fun n => hmf (n + N)).nullMeasurableSet)
        htail_anti ⟨0, measure_ne_top P _⟩
      rwa [htail_inter, measure_empty] at h
    obtain ⟨N, hN⟩ : ∃ N : ℕ, P (tail N) ≤ ε / 2 := by
      obtain ⟨N, hN⟩ := (htail_tend.eventually (eventually_lt_nhds hε2)).exists
      exact ⟨N, hN.le⟩
    by_cases hN0 : N = 0
    · subst hN0
      refine ⟨∅, empty_mem_measurableCylinders _, ?_⟩
      have hsd : symmDiff (⋃ n, f n) ∅ = tail 0 := by ext x; simp [symmDiff, tail]
      rw [hsd]; exact hN.trans ENNReal.half_le_self
    · have hNpos : (N : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr hN0
      have hδ : (0 : ℝ≥0∞) < ε / (2 * N) :=
        ENNReal.div_pos hε.ne' (ENNReal.mul_ne_top (by norm_num) (ENNReal.natCast_ne_top N))
      choose C hC hCle using fun n => ih n (ε / (2 * N)) hδ
      let U : Set Config := ⋃ n ∈ Finset.range N, C n
      have hU : U ∈ measurableCylinders (fun _ : Bond => Bool) := by
        have hring : IsSetRing (measurableCylinders (fun _ : Bond => Bool)) :=
          isSetRing_measurableCylinders
        exact hring.biUnion_mem (Finset.range N) (fun n _ => hC n)
      refine ⟨U, hU, ?_⟩
      have hsub : symmDiff (⋃ n, f n) U ⊆
          (⋃ n ∈ Finset.range N, symmDiff (f n) (C n)) ∪ tail N := by
        intro x hx
        rcases hx with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩
        · obtain ⟨n, hn⟩ := mem_iUnion.mp hx1
          by_cases hlt : n < N
          · left
            refine mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hlt, Or.inl ⟨hn, ?_⟩⟩
            intro hxn; exact hx2 (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr hlt, hxn⟩)
          · right
            refine mem_iUnion.mpr ⟨n - N, ?_⟩
            rwa [Nat.sub_add_cancel (Nat.le_of_not_lt hlt)]
        · obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp hx1
          left
          refine mem_iUnion₂.mpr ⟨n, hn, Or.inr ⟨hxn, ?_⟩⟩
          intro hfn; exact hx2 (mem_iUnion.mpr ⟨n, hfn⟩)
      calc P (symmDiff (⋃ n, f n) U)
          ≤ P ((⋃ n ∈ Finset.range N, symmDiff (f n) (C n)) ∪ tail N) := measure_mono hsub
        _ ≤ P (⋃ n ∈ Finset.range N, symmDiff (f n) (C n)) + P (tail N) := measure_union_le _ _
        _ ≤ (∑ n ∈ Finset.range N, P (symmDiff (f n) (C n))) + P (tail N) :=
            add_le_add_left (measure_biUnion_finset_le _ _) _
        _ ≤ (∑ _n ∈ Finset.range N, ε / (2 * N)) + ε / 2 :=
            add_le_add (Finset.sum_le_sum fun n _ => hCle n) hN
        _ = ε / 2 + ε / 2 := by
            congr 1
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
              ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
              mul_comm (2 : ℝ≥0∞)⁻¹ (N : ℝ≥0∞)⁻¹, mul_assoc, ← mul_assoc (N : ℝ≥0∞),
              ENNReal.mul_inv_cancel hNpos (ENNReal.natCast_ne_top N), one_mul,
              ← ENNReal.div_eq_inv_mul]
        _ = ε := ENNReal.add_halves ε

private lemma P_cylinder_inter_disjoint {I J : Finset Bond} (hIJ : Disjoint I J)
    {S : Set (↥I → Bool)} {T : Set (↥J → Bool)} :
    P (cylinder (α := fun _ : Bond => Bool) I S ∩ cylinder (α := fun _ : Bond => Bool) J T) =
      P (cylinder (α := fun _ : Bond => Bool) I S) * P (cylinder (α := fun _ : Bond => Bool) J T) := by
  classical
  let U : Set (↥(I ∪ J) → Bool) :=
    {x | (fun i : I => x ⟨i.1, Finset.mem_union_left J i.2⟩) ∈ S ∧
         (fun j : J => x ⟨j.1, Finset.mem_union_right I j.2⟩) ∈ T}
  have hEq : cylinder (α := fun _ : Bond => Bool) I S ∩
      cylinder (α := fun _ : Bond => Bool) J T =
      cylinder (α := fun _ : Bond => Bool) (I ∪ J) U := by ext ω; exact Iff.rfl
  rw [hEq]; unfold P
  rw [Measure.infinitePi_cylinder (μ := fun _ : Bond => coin) (s := I ∪ J) .of_discrete,
    Measure.infinitePi_cylinder (μ := fun _ : Bond => coin) (s := I) .of_discrete,
    Measure.infinitePi_cylinder (μ := fun _ : Bond => coin) (s := J) .of_discrete,
    pi_count_bool (I ∪ J) U, pi_count_bool I S, pi_count_bool J T]
  let e : (↥(I ∪ J) → Bool) ≃ (↥I → Bool) × (↥J → Bool) :=
    { toFun := fun x =>
        (fun i => x ⟨i.1, Finset.mem_union_left J i.2⟩,
         fun j => x ⟨j.1, Finset.mem_union_right I j.2⟩)
      invFun := fun p k =>
        if hk : k.1 ∈ I then p.1 ⟨k.1, hk⟩
        else p.2 ⟨k.1, (Finset.mem_union.mp k.2).resolve_left hk⟩
      left_inv := fun x => by funext k; by_cases hk : k.1 ∈ I <;> simp [hk]
      right_inv := by
        rintro ⟨a, b⟩; ext i
        · simp [i.2]
        · have hj : i.1 ∉ I := Finset.disjoint_right.mp hIJ i.2; simp [hj] }
  have hcard : U.ncard = S.ncard * T.ncard := by
    rw [← Set.ncard_prod]
    have himg : e '' U = S ×ˢ T := by
      ext ⟨a, b⟩; simp only [mem_image, mem_prod]
      constructor
      · rintro ⟨x, hx, hxe⟩
        have h1 : (e x).1 = a := congrArg Prod.fst hxe
        have h2 : (e x).2 = b := congrArg Prod.snd hxe
        exact ⟨h1 ▸ hx.1, h2 ▸ hx.2⟩
      · rintro ⟨ha, hb⟩
        refine ⟨e.symm (a, b), ?_, e.apply_symm_apply _⟩
        have hre := e.apply_symm_apply (a, b)
        exact ⟨by convert ha using 1; exact congrArg Prod.fst hre,
               by convert hb using 1; exact congrArg Prod.snd hre⟩
    rw [← himg, Set.ncard_image_of_injective _ e.injective]
  rw [hcard, Nat.cast_mul, Finset.card_union_of_disjoint hIJ, pow_add]
  exact mul_mul_mul_comm _ _ _ _

private lemma measure_toReal_abs_sub_le_symmDiff {A B : Set Config} {δ : ℝ} (hδ : 0 ≤ δ)
    (hle : P (symmDiff A B) ≤ ENNReal.ofReal δ) :
    |(P A).toReal - (P B).toReal| ≤ δ := by
  have h1 : P A ≤ P B + P (symmDiff A B) :=
    (measure_mono fun x hx => by by_cases h : x ∈ B <;> simp [symmDiff, hx, h]).trans (measure_union_le _ _)
  have h2 : P B ≤ P A + P (symmDiff A B) :=
    (measure_mono fun x hx => by by_cases h : x ∈ A <;> simp [symmDiff, hx, h]).trans (measure_union_le _ _)
  have h1r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩) h1
  have h2r := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top P _, measure_ne_top P _⟩) h2
  rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at h1r h2r
  have hler : (P (symmDiff A B)).toReal ≤ δ := by
    simpa [ENNReal.toReal_ofReal hδ] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [abs_le]; constructor <;> linarith

private lemma ergodic_shift_x {A : Set Config} (hA : MeasurableSet A)
    (hinv : shiftConfig (1, 0) ⁻¹' A = A) : P A = 0 ∨ P A = 1 := by
  have hinv_n : ∀ n : ℕ, shiftConfig ((n : ℤ), 0) ⁻¹' A = A := by
    intro n
    induction n with
    | zero =>
      ext ω
      have : shiftConfig (0, 0) ω = ω := by ext ⟨t, u, v⟩; simp [shiftConfig, shiftBond]
      simp [this]
    | succ n ih =>
      have hcomp : shiftConfig (((n + 1 : ℕ) : ℤ), 0) =
          shiftConfig ((n : ℤ), 0) ∘ shiftConfig (1, 0) := by
        ext ω ⟨t, u, v⟩
        simp only [Function.comp_apply, shiftConfig, shiftBond, Equiv.coe_fn_mk]
        congr 2; ext <;> dsimp only <;> omega
      rw [hcomp, Set.preimage_comp, ih, hinv]
  have hsq : P A = P A * P A := by
    have hdiff : ∀ ε : ℝ, 0 < ε → |(P A).toReal - (P A).toReal * (P A).toReal| ≤ 4 * ε := by
      intro ε hε
      have hε_pos : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
      obtain ⟨C, hC, hle⟩ := exists_cylinder_approx hA (ENNReal.ofReal ε) hε_pos
      obtain ⟨I, S, _, rfl⟩ := (mem_measurableCylinders C).mp hC
      obtain ⟨n, hn⟩ : ∃ n : ℕ, Disjoint I (I.image (shiftBond ((n : ℤ), 0))) := by
        by_cases hI : I.Nonempty
        · let M : ℕ := I.sup (fun b : Bond => b.2.1.natAbs)
          refine ⟨2 * M + 1, Finset.disjoint_left.mpr fun b hb hb' => ?_⟩
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb'
          have h1 : a.2.1.natAbs ≤ M := Finset.le_sup (f := fun b : Bond => b.2.1.natAbs) ha
          have h2 : (shiftBond ((2 * M + 1 : ℕ), 0) a).2.1.natAbs ≤ M :=
            Finset.le_sup (f := fun b : Bond => b.2.1.natAbs) hb
          simp only [shiftBond, Equiv.coe_fn_mk] at h2; omega
        · rw [Finset.not_nonempty_iff_eq_empty.mp hI]; exact ⟨0, by simp⟩
      let J := I.image (shiftBond ((n : ℤ), 0))
      let T : Set (↥J → Bool) :=
        {y | (fun i : I => y ⟨shiftBond ((n : ℤ), 0) i.1, Finset.mem_image_of_mem _ i.2⟩) ∈ S}
      have hshiftC : shiftConfig ((n : ℤ), 0) ⁻¹' cylinder (α := fun _ : Bond => Bool) I S =
          cylinder (α := fun _ : Bond => Bool) J T := by ext ω; exact Iff.rfl
      have hmp := measurePreserving_shiftConfig ((n : ℤ), 0)
      have hmC : MeasurableSet (cylinder (α := fun _ : Bond => Bool) I S) :=
        measurableSet_cylinder_bool I S
      have hPC : P (cylinder (α := fun _ : Bond => Bool) J T) =
          P (cylinder (α := fun _ : Bond => Bool) I S) := by
        rw [← hshiftC, hmp.measure_preimage hmC.nullMeasurableSet]
      have hindep : P (cylinder (α := fun _ : Bond => Bool) I S ∩
          cylinder (α := fun _ : Bond => Bool) J T) =
          P (cylinder (α := fun _ : Bond => Bool) I S) * P (cylinder (α := fun _ : Bond => Bool) I S) := by
        rw [P_cylinder_inter_disjoint hn, hPC]
      have hAC : |(P A).toReal - (P (cylinder (α := fun _ : Bond => Bool) I S)).toReal| ≤ ε :=
        measure_toReal_abs_sub_le_symmDiff hε.le hle
      have hAinter : |(P A).toReal - (P (cylinder (α := fun _ : Bond => Bool) I S ∩
          cylinder (α := fun _ : Bond => Bool) J T)).toReal| ≤ 2 * ε := by
        have hAe : A = A ∩ (shiftConfig ((n : ℤ), 0) ⁻¹' A) := by rw [hinv_n n, inter_self]
        have hsd : symmDiff A (cylinder (α := fun _ : Bond => Bool) I S ∩
              cylinder (α := fun _ : Bond => Bool) J T) ⊆
            symmDiff A (cylinder (α := fun _ : Bond => Bool) I S) ∪
              shiftConfig ((n : ℤ), 0) ⁻¹' symmDiff A (cylinder (α := fun _ : Bond => Bool) I S) := by
          intro x hx; rw [hAe, ← hshiftC] at hx
          rcases hx with ⟨⟨h1, h2⟩, h3⟩ | ⟨⟨h1, h2⟩, h3⟩
          · by_cases hc : x ∈ cylinder (α := fun _ : Bond => Bool) I S
            · right; exact Or.inl ⟨h2, fun h => h3 ⟨hc, h⟩⟩
            · left; exact Or.inl ⟨h1, hc⟩
          · by_cases ha : x ∈ A
            · right; exact Or.inr ⟨h2, fun h => h3 ⟨ha, h⟩⟩
            · left; exact Or.inr ⟨h1, ha⟩
        have hsd_m : P (symmDiff A (cylinder (α := fun _ : Bond => Bool) I S ∩
              cylinder (α := fun _ : Bond => Bool) J T)) ≤ ENNReal.ofReal (2 * ε) := by
          calc P _ ≤ P (symmDiff A (cylinder (α := fun _ : Bond => Bool) I S)) +
                  P (shiftConfig ((n : ℤ), 0) ⁻¹' symmDiff A (cylinder (α := fun _ : Bond => Bool) I S)) :=
                (measure_mono hsd).trans (measure_union_le _ _)
            _ = P (symmDiff A (cylinder (α := fun _ : Bond => Bool) I S)) +
                  P (symmDiff A (cylinder (α := fun _ : Bond => Bool) I S)) := by
                congr 1; exact hmp.measure_preimage (hA.symmDiff hmC).nullMeasurableSet
            _ ≤ ENNReal.ofReal ε + ENNReal.ofReal ε := add_le_add hle hle
            _ = ENNReal.ofReal (2 * ε) := by rw [← ENNReal.ofReal_add hε.le hε.le, two_mul]
        exact measure_toReal_abs_sub_le_symmDiff (by linarith) hsd_m
      have hPA_le : (P A).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono (by simp) (prob_le_one (μ := P) (s := A))
      have hPC_le : (P (cylinder (α := fun _ : Bond => Bool) I S)).toReal ≤ 1 := by
        simpa using ENNReal.toReal_mono (by simp)
          (prob_le_one (μ := P) (s := cylinder (α := fun _ : Bond => Bool) I S))
      have hPA_nn : 0 ≤ (P A).toReal := ENNReal.toReal_nonneg
      have hPC_nn : 0 ≤ (P (cylinder (α := fun _ : Bond => Bool) I S)).toReal := ENNReal.toReal_nonneg
      rw [hindep, ENNReal.toReal_mul] at hAinter
      have hsq_diff : |(P (cylinder (α := fun _ : Bond => Bool) I S)).toReal *
          (P (cylinder (α := fun _ : Bond => Bool) I S)).toReal -
          (P A).toReal * (P A).toReal| ≤ 2 * ε := by
        have : (P (cylinder (α := fun _ : Bond => Bool) I S)).toReal *
            (P (cylinder (α := fun _ : Bond => Bool) I S)).toReal -
            (P A).toReal * (P A).toReal =
            ((P (cylinder (α := fun _ : Bond => Bool) I S)).toReal - (P A).toReal) *
            ((P (cylinder (α := fun _ : Bond => Bool) I S)).toReal + (P A).toReal) := by ring
        rw [this, abs_mul, abs_of_nonneg (add_nonneg hPC_nn hPA_nn)]
        have hca : |(P (cylinder (α := fun _ : Bond => Bool) I S)).toReal - (P A).toReal| ≤ ε := by
          rwa [abs_sub_comm]
        nlinarith
      have htri := abs_add_le
        ((P A).toReal - (P (cylinder (α := fun _ : Bond => Bool) I S)).toReal *
          (P (cylinder (α := fun _ : Bond => Bool) I S)).toReal)
        ((P (cylinder (α := fun _ : Bond => Bool) I S)).toReal *
          (P (cylinder (α := fun _ : Bond => Bool) I S)).toReal - (P A).toReal * (P A).toReal)
      have heq : ((P A).toReal - (P (cylinder (α := fun _ : Bond => Bool) I S)).toReal *
            (P (cylinder (α := fun _ : Bond => Bool) I S)).toReal) +
          ((P (cylinder (α := fun _ : Bond => Bool) I S)).toReal *
            (P (cylinder (α := fun _ : Bond => Bool) I S)).toReal - (P A).toReal * (P A).toReal) =
          (P A).toReal - (P A).toReal * (P A).toReal := by ring
      rw [heq] at htri; linarith
    have hzero : (P A).toReal - (P A).toReal * (P A).toReal = 0 := by
      by_contra hne
      have hpos : 0 < |(P A).toReal - (P A).toReal * (P A).toReal| := abs_pos.mpr hne
      have := hdiff (|(P A).toReal - (P A).toReal * (P A).toReal| / 8) (by linarith)
      linarith
    have htoReal : (P A).toReal = (P A * P A).toReal := by rw [ENNReal.toReal_mul]; linarith
    exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P A)
      (ENNReal.mul_ne_top (measure_ne_top P A) (measure_ne_top P A))).mp htoReal
  have hr : (P A).toReal * (1 - (P A).toReal) = 0 := by
    have := congrArg ENNReal.toReal hsq; rw [ENNReal.toReal_mul] at this; linarith
  rcases mul_eq_zero.mp hr with h0 | h1
  · left; exact (ENNReal.toReal_eq_zero_iff (P A)).mp h0 |>.resolve_right (measure_ne_top P A)
  · right; exact (ENNReal.toReal_eq_one_iff (P A)).mp (by linarith)

private def rewire (F : Finset Bond) (c : Bond → Bool) (ω : Config) : Config :=
  fun b => if b ∈ F then c b else ω b

private lemma measurable_rewire (F : Finset Bond) (c : Bond → Bool) : Measurable (rewire F c) := by
  refine measurable_pi_lambda _ fun b => ?_
  dsimp [rewire]; split_ifs
  · exact measurable_const
  · exact measurable_pi_apply b

private lemma finite_energy (F : Finset Bond) (c : Bond → Bool) {A B : Set Config}
    (hA : MeasurableSet A) (hAB : ∀ ω ∈ A, rewire F c ω ∈ B) :
    ((2 : ℝ≥0∞)⁻¹) ^ F.card * P A ≤ P B := by
  classical
  let E : Set Config := {ω | ∀ b ∈ F, ω b = c b}
  let res : Config → (↥F → Bool) × ({b // b ∉ F} → Bool) :=
    fun ω => (fun b => ω b.1, fun b => ω b.1)
  have hres_meas : Measurable res :=
    (measurable_pi_lambda _ fun b => measurable_pi_apply b.1).prodMk
      (measurable_pi_lambda _ fun b => measurable_pi_apply b.1)
  have hmap : P.map res =
      (Measure.infinitePi (fun _ : ↥F => coin)).prod
      (Measure.infinitePi (fun _ : {b // b ∉ F} => coin)) := by
    symm
    refine Measure.prod_eq fun U V hU hV => ?_
    rw [Measure.map_apply hres_meas (hU.prod hV)]
    induction V, hV using MeasurableSpace.induction_on_inter
        generateFrom_measurableCylinders.symm isPiSystem_measurableCylinders with
    | empty => simp
    | basic V hV =>
      obtain ⟨J, T, _, rfl⟩ := (mem_measurableCylinders V).mp hV
      let J' : Finset Bond := J.map ⟨Subtype.val, Subtype.val_injective⟩
      have hdisj : Disjoint F J' := by
        rw [Finset.disjoint_left]
        intro b hb hb'
        obtain ⟨⟨b', hb'n⟩, _, rfl⟩ := Finset.mem_map.mp hb'
        exact hb'n hb
      let T' : Set (↥J' → Bool) :=
        {y | (fun j : J => y ⟨j.1.1, Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩) ∈ T}
      have hpre : res ⁻¹' (U ×ˢ cylinder (α := fun _ : {b // b ∉ F} => Bool) J T) =
          cylinder (α := fun _ : Bond => Bool) F U ∩ cylinder (α := fun _ : Bond => Bool) J' T' := by
        ext ω; exact Iff.rfl
      rw [hpre, P_cylinder_inter_disjoint hdisj]; unfold P
      rw [Measure.infinitePi_cylinder (μ := fun _ : Bond => coin) (s := F) .of_discrete,
        Measure.infinitePi_cylinder (μ := fun _ : Bond => coin) (s := J') .of_discrete,
        Measure.infinitePi_eq_pi,
        Measure.infinitePi_cylinder (μ := fun _ : {b // b ∉ F} => coin) (s := J) .of_discrete]
      congr 1
      let eJ : ↥J ≃ ↥J' :=
        { toFun := fun j => ⟨j.1.1, Finset.mem_map.mpr ⟨j.1, j.2, rfl⟩⟩
          invFun := fun j' =>
            ⟨⟨j'.1, by obtain ⟨a, _, ha⟩ := Finset.mem_map.mp j'.2; exact ha ▸ a.2⟩,
             by obtain ⟨a, ha, hval⟩ := Finset.mem_map.mp j'.2
                have haeq : (⟨j'.1, by obtain ⟨a', _, ha'⟩ := Finset.mem_map.mp j'.2; exact ha' ▸ a'.2⟩ :
                  {b // b ∉ F}) = a := Subtype.ext hval.symm
                exact haeq ▸ ha⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hJmap := Measure.infinitePi_map_piCongrLeft (fun _ : ↥J' => coin) eJ
      rw [Measure.infinitePi_eq_pi, Measure.infinitePi_eq_pi] at hJmap
      rw [← hJmap, Measure.map_apply (by fun_prop) .of_discrete]
      congr 1
    | compl V hV ih =>
      have h1 : res ⁻¹' (U ×ˢ Vᶜ) = res ⁻¹' (U ×ˢ Set.univ) \ res ⁻¹' (U ×ˢ V) := by
        ext x; simp only [mem_preimage, mem_prod, mem_compl_iff, Set.mem_sdiff, mem_univ, and_true]; tauto
      have hsub : res ⁻¹' (U ×ˢ V) ⊆ res ⁻¹' (U ×ˢ Set.univ) :=
        preimage_mono (prod_mono_right (subset_univ V))
      have huniv : P (res ⁻¹' (U ×ˢ Set.univ)) = Measure.infinitePi (fun _ : ↥F => coin) U * 1 := by
        have : res ⁻¹' (U ×ˢ Set.univ) = cylinder (α := fun _ : Bond => Bool) F U := by
          ext ω; simp only [mem_preimage, mem_prod, mem_univ, and_true]; exact Iff.rfl
        rw [this]; unfold P
        rw [Measure.infinitePi_cylinder (μ := fun _ : Bond => coin) (s := F) .of_discrete,
          Measure.infinitePi_eq_pi, mul_one]
      rw [h1, measure_sdiff hsub (hres_meas (hU.prod hV)).nullMeasurableSet (measure_ne_top P _),
        huniv, ih, measure_compl hV (measure_ne_top _ _), measure_univ,
        ENNReal.mul_sub (fun _ _ => measure_ne_top _ _)]
    | iUnion f hdisj hmf ih =>
      rw [prod_iUnion, preimage_iUnion, measure_iUnion, measure_iUnion hdisj hmf,
        ← ENNReal.tsum_mul_left]
      · congr 1; funext n; exact ih n
      · intro i j hij; exact Disjoint.preimage res (Disjoint.set_prod_right (hdisj hij) U U)
      · intro n; exact hres_meas (hU.prod (hmf n))
  have hindep_compl : ∀ {S : Set Config}, MeasurableSet S →
      (∀ ω, ω ∈ S ↔ rewire F c ω ∈ S) → P (E ∩ S) = ((2 : ℝ≥0∞)⁻¹) ^ F.card * P S := by
    intro S hS hSind
    let S' : Set ({b // b ∉ F} → Bool) := {η | (fun b => if h : b ∈ F then c b else η ⟨b, h⟩) ∈ S}
    have hS'_meas : MeasurableSet S' := by
      have hm : Measurable (fun (η : {b // b ∉ F} → Bool) (b : Bond) =>
          if h : b ∈ F then c b else η ⟨b, h⟩) := by
        refine measurable_pi_lambda _ fun b => ?_
        split_ifs with h
        · exact measurable_const
        · exact measurable_pi_apply (⟨b, h⟩ : {b // b ∉ F})
      exact hm hS
    have hS_eq : S = (fun ω (b : {b // b ∉ F}) => ω b.1) ⁻¹' S' := by
      ext ω; simp only [mem_preimage, S', mem_ofPred_eq]; rw [hSind ω]
      have : (fun b => if h : b ∈ F then c b else ω b) = rewire F c ω := by ext b; simp [rewire]
      rw [this]
    have hpre : E ∩ S = res ⁻¹' ({x : ↥F → Bool | ∀ b : ↥F, x b = c b.1} ×ˢ S') := by
      rw [hS_eq]; ext ω; simp [E, res]
    rw [hpre, ← Measure.map_apply hres_meas (MeasurableSet.of_discrete.prod hS'_meas),
      hmap, Measure.prod_prod]
    congr 1
    · rw [Measure.infinitePi_eq_pi]
      have : ({x : ↥F → Bool | ∀ b : ↥F, x b = c b.1} : Set (↥F → Bool)) =
          Set.univ.pi (fun b : ↥F => ({c b.1} : Set Bool)) := by ext x; simp
      rw [this, Measure.pi_pi]; simp [coin_singleton]
    · have hproj : P.map (fun ω (b : {b // b ∉ F}) => ω b.1) =
          Measure.infinitePi (fun _ : {b // b ∉ F} => coin) := by
        have h := congrArg (Measure.map Prod.snd) hmap
        rw [Measure.map_map measurable_snd hres_meas, Measure.map_snd_prod, measure_univ, one_smul] at h
        exact h
      rw [hS_eq, ← Measure.map_apply (measurable_pi_lambda _ fun b => measurable_pi_apply b.1) hS'_meas,
        hproj]
  let S : Set Config := ⋃ d : ↥F → Bool,
    rewire F (fun b => if h : b ∈ F then d ⟨b, h⟩ else false) ⁻¹' A
  have hS_meas : MeasurableSet S := MeasurableSet.iUnion fun d => measurable_rewire F _ hA
  have hA_sub_S : A ⊆ S := by
    intro ω hω
    refine mem_iUnion.mpr ⟨fun b => ω b.1, ?_⟩
    show rewire F (fun b => if h : b ∈ F then ω b else false) ω ∈ A
    have : rewire F (fun b => if h : b ∈ F then ω b else false) ω = ω := by
      ext b; by_cases hb : b ∈ F <;> simp [rewire, hb]
    rwa [this]
  have hS_ind : ∀ ω, ω ∈ S ↔ rewire F c ω ∈ S := by
    intro ω; simp only [S, mem_iUnion, mem_preimage]
    refine exists_congr fun d => ?_
    have : rewire F (fun b => if h : b ∈ F then d ⟨b, h⟩ else false) (rewire F c ω) =
        rewire F (fun b => if h : b ∈ F then d ⟨b, h⟩ else false) ω := by
      ext b; by_cases hb : b ∈ F <;> simp [rewire, hb]
    rw [this]
  have hES_sub_B : E ∩ S ⊆ B := by
    rintro ω ⟨hωE, hωS⟩
    obtain ⟨d, hd⟩ := mem_iUnion.mp hωS
    have hre := hAB _ hd
    have heq : rewire F c (rewire F (fun b => if h : b ∈ F then d ⟨b, h⟩ else false) ω) = ω := by
      ext b; by_cases hb : b ∈ F
      · simp [rewire, hb, hωE b hb]
      · simp [rewire, hb]
    rwa [heq] at hre
  calc ((2 : ℝ≥0∞)⁻¹) ^ F.card * P A
      ≤ ((2 : ℝ≥0∞)⁻¹) ^ F.card * P S := mul_le_mul_right (measure_mono hA_sub_S) _
    _ = P (E ∩ S) := (hindep_compl hS_meas hS_ind).symm
    _ ≤ P B := measure_mono hES_sub_B

private lemma harris_fkg_finset {ι : Type*} [DecidableEq ι] (F : Finset ι) :
    ∀ (f g : (↥F → Bool) → ℝ),
      (∀ x y, (∀ i, x i ≤ y i) → f x ≤ f y) →
      (∀ x y, (∀ i, x i ≤ y i) → g x ≤ g y) →
      (∑ x : ↥F → Bool, f x) * (∑ x : ↥F → Bool, g x) ≤
        (2 : ℝ) ^ F.card * ∑ x : ↥F → Bool, f x * g x := by
  induction F using Finset.induction_on with
  | empty =>
    intro f g _ _
    let x0 : ↥(∅ : Finset ι) → Bool := fun i => False.elim (Finset.notMem_empty _ i.2)
    have h1 : ∀ h : (↥(∅ : Finset ι) → Bool) → ℝ, ∑ x : ↥(∅ : Finset ι) → Bool, h x = h x0 := by
      intro h; rw [Finset.sum_eq_single x0]
      · intro b _ hb; exfalso; apply hb; funext i; exact False.elim (Finset.notMem_empty _ i.2)
      · intro h0; exfalso; exact h0 (Finset.mem_univ x0)
    rw [h1 f, h1 g, h1 (fun x => f x * g x)]; simp
  | insert a s ha ih =>
    intro f g hf hg
    let extB (b : Bool) (y : ↥s → Bool) : ↥(insert a s) → Bool :=
      fun i => if h : i.1 = a then b else y ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
    have hsum : ∀ h : (↥(insert a s) → Bool) → ℝ,
        ∑ x : ↥(insert a s) → Bool, h x =
          (∑ y : ↥s → Bool, h (extB false y)) + ∑ y : ↥s → Bool, h (extB true y) := by
      intro h
      let e : (↥(insert a s) → Bool) ≃ Bool × (↥s → Bool) :=
        { toFun := fun x => (x ⟨a, Finset.mem_insert_self a s⟩,
            fun j => x ⟨j.1, Finset.mem_insert_of_mem j.2⟩)
          invFun := fun p => extB p.1 p.2
          left_inv := by
            intro x; funext i; by_cases hi : i.1 = a
            · simp only [extB, hi, ↓reduceDIte]; congr 1; exact Subtype.ext hi.symm
            · simp only [extB, hi, ↓reduceDIte]
          right_inv := by
            rintro ⟨b, y⟩; ext
            · simp [extB]
            · rename_i j; have hja : j.1 ≠ a := fun h => ha (h ▸ j.2); simp [extB, hja] }
      rw [Fintype.sum_equiv e _ (fun p => h (extB p.1 p.2)) (fun x => by
        change h x = h (e.symm (e x)); rw [e.symm_apply_apply]),
        Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    let f0 (y : ↥s → Bool) := f (extB false y)
    let f1 (y : ↥s → Bool) := f (extB true y)
    let g0 (y : ↥s → Bool) := g (extB false y)
    let g1 (y : ↥s → Bool) := g (extB true y)
    have hmono : ∀ (b : Bool) (y z : ↥s → Bool), (∀ j, y j ≤ z j) → ∀ i, extB b y i ≤ extB b z i := by
      intro b y z hyz i; dsimp [extB]; split_ifs
      · exact le_rfl
      · exact hyz _
    have h01f : ∀ y, f0 y ≤ f1 y := fun y => hf _ _ fun i => by dsimp [extB]; split_ifs <;> simp
    have h01g : ∀ y, g0 y ≤ g1 y := fun y => hg _ _ fun i => by dsimp [extB]; split_ifs <;> simp
    have ih0 := ih f0 g0 (fun y z h => hf _ _ (hmono false y z h)) (fun y z h => hg _ _ (hmono false y z h))
    have ih1 := ih f1 g1 (fun y z h => hf _ _ (hmono true y z h)) (fun y z h => hg _ _ (hmono true y z h))
    have hcheb : (∑ y, f0 y) * (∑ y, g1 y) + (∑ y, f1 y) * (∑ y, g0 y) ≤
        (∑ y, f0 y) * (∑ y, g0 y) + (∑ y, f1 y) * (∑ y, g1 y) := by
      have hsf : ∑ y, f0 y ≤ ∑ y, f1 y := Finset.sum_le_sum fun y _ => h01f y
      have hsg : ∑ y, g0 y ≤ ∑ y, g1 y := Finset.sum_le_sum fun y _ => h01g y
      nlinarith
    rw [hsum f, hsum g, hsum (fun x => f x * g x), Finset.card_insert_of_notMem ha, pow_succ]
    change (∑ y, f0 y + ∑ y, f1 y) * (∑ y, g0 y + ∑ y, g1 y) ≤
      (2 : ℝ) ^ s.card * 2 * (∑ y, f0 y * g0 y + ∑ y, f1 y * g1 y)
    nlinarith

private lemma harris_fkg_cylinder {F : Finset Bond} {A B : Set Config}
    (hA : ∃ T : Set (↥F → Bool), A = cylinder (α := fun _ : Bond => Bool) F T)
    (hB : ∃ T : Set (↥F → Bool), B = cylinder (α := fun _ : Bond => Bool) F T)
    (hA_inc : ∀ ω₁ ω₂, (∀ b, ω₁ b ≤ ω₂ b) → ω₁ ∈ A → ω₂ ∈ A)
    (hB_inc : ∀ ω₁ ω₂, (∀ b, ω₁ b ≤ ω₂ b) → ω₁ ∈ B → ω₂ ∈ B) :
    P A * P B ≤ P (A ∩ B) := by
  classical
  obtain ⟨S, rfl⟩ := hA; obtain ⟨T, rfl⟩ := hB
  have hAB : cylinder (α := fun _ : Bond => Bool) F S ∩ cylinder (α := fun _ : Bond => Bool) F T =
      cylinder (α := fun _ : Bond => Bool) F (S ∩ T) := by ext ω; exact Iff.rfl
  rw [hAB]; unfold P
  rw [Measure.infinitePi_cylinder (μ := fun _ : Bond => coin) (s := F) .of_discrete,
    Measure.infinitePi_cylinder (μ := fun _ : Bond => coin) (s := F) .of_discrete,
    Measure.infinitePi_cylinder (μ := fun _ : Bond => coin) (s := F) .of_discrete]
  have hcount : ∀ (U : Set (↥F → Bool)),
      (Measure.pi (fun _ : F => coin) U).toReal =
        (∑ x : ↥F → Bool, if x ∈ U then (1 : ℝ) else 0) / (2 : ℝ) ^ F.card := by
    intro U
    rw [pi_count_bool F U, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      Finset.sum_boole, div_eq_mul_inv, inv_pow]
    congr 2
    rw [← Set.ncard_coe_finset (Finset.univ.filter (fun x : ↥F → Bool => x ∈ U))]
    congr 1; ext x; simp
  have hinc : ∀ (U : Set (↥F → Bool)),
      (∀ ω₁ ω₂, (∀ b, ω₁ b ≤ ω₂ b) → ω₁ ∈ cylinder (α := fun _ : Bond => Bool) F U →
        ω₂ ∈ cylinder (α := fun _ : Bond => Bool) F U) →
      ∀ x y : ↥F → Bool, (∀ i, x i ≤ y i) →
        (if x ∈ U then (1 : ℝ) else 0) ≤ (if y ∈ U then 1 else 0) := by
    intro U hU x y hxy; split_ifs with hx hy
    · exact le_rfl
    · exfalso
      let ω₁ : Config := fun b => if h : b ∈ F then x ⟨b, h⟩ else false
      let ω₂ : Config := fun b => if h : b ∈ F then y ⟨b, h⟩ else false
      have h12 : ∀ b, ω₁ b ≤ ω₂ b := fun b => by
        dsimp [ω₁, ω₂]; split_ifs with h
        · exact hxy ⟨b, h⟩
        · exact le_rfl
      have hres1 : F.restrict ω₁ = x := by ext ⟨b, hb⟩; simp [Finset.restrict, ω₁, hb]
      have hres2 : F.restrict ω₂ = y := by ext ⟨b, hb⟩; simp [Finset.restrict, ω₂, hb]
      have hω₂ := hU ω₁ ω₂ h12 (by change F.restrict ω₁ ∈ U; rwa [hres1])
      exact hy (by change F.restrict ω₂ ∈ U at hω₂; rwa [hres2] at hω₂)
    · norm_num
    · exact le_rfl
  have hfkg := harris_fkg_finset F _ _ (hinc S hA_inc) (hinc T hB_inc)
  have hprod : ∀ x : ↥F → Bool,
      (if x ∈ S then (1 : ℝ) else 0) * (if x ∈ T then 1 else 0) =
        if x ∈ S ∩ T then 1 else 0 := fun x => by
    by_cases hx : x ∈ S <;> by_cases hy : x ∈ T <;> simp [hx, hy]
  simp_rw [hprod] at hfkg
  have hreal : (Measure.pi (fun _ : F => coin) S * Measure.pi (fun _ : F => coin) T).toReal ≤
      (Measure.pi (fun _ : F => coin) (S ∩ T)).toReal := by
    rw [ENNReal.toReal_mul, hcount S, hcount T, hcount (S ∩ T)]
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ F.card := by positivity
    rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) h2pos]
    simpa [mul_assoc, mul_comm, mul_left_comm] using mul_le_mul_of_nonneg_right hfkg h2pos.le
  exact (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (measure_ne_top _ _)).mp hreal

private lemma harris_fkg_cylinder_dec {F : Finset Bond} {A B : Set Config}
    (hA : ∃ T : Set (↥F → Bool), A = cylinder (α := fun _ : Bond => Bool) F T)
    (hB : ∃ T : Set (↥F → Bool), B = cylinder (α := fun _ : Bond => Bool) F T)
    (hA_dec : ∀ ω₁ ω₂, (∀ b, ω₁ b ≤ ω₂ b) → ω₂ ∈ A → ω₁ ∈ A)
    (hB_dec : ∀ ω₁ ω₂, (∀ b, ω₁ b ≤ ω₂ b) → ω₂ ∈ B → ω₁ ∈ B) :
    P A * P B ≤ P (A ∩ B) := by
  let flipAll : Config → Config := fun ω b => !(ω b)
  have hmp : MeasurePreserving flipAll P P := by
    have : flipAll = fun ω b => if (fun _ : Bond => true) b then !(ω b) else ω b := by
      ext ω b; simp [flipAll]
    rw [this]; exact measurePreserving_flip (fun _ => true)
  have hA' : ∃ T : Set (↥F → Bool), flipAll ⁻¹' A = cylinder (α := fun _ : Bond => Bool) F T := by
    obtain ⟨T, rfl⟩ := hA; exact ⟨(fun x i => !(x i)) ⁻¹' T, by ext ω; exact Iff.rfl⟩
  have hB' : ∃ T : Set (↥F → Bool), flipAll ⁻¹' B = cylinder (α := fun _ : Bond => Bool) F T := by
    obtain ⟨T, rfl⟩ := hB; exact ⟨(fun x i => !(x i)) ⁻¹' T, by ext ω; exact Iff.rfl⟩
  have h1 := harris_fkg_cylinder hA' hB'
    (fun ω₁ ω₂ h12 h1 => hA_dec (flipAll ω₂) (flipAll ω₁) (fun b => by
      have := h12 b; cases h₁ : ω₁ b <;> cases h₂ : ω₂ b <;> simp_all [flipAll]) h1)
    (fun ω₁ ω₂ h12 h1 => hB_dec (flipAll ω₂) (flipAll ω₁) (fun b => by
      have := h12 b; cases h₁ : ω₁ b <;> cases h₂ : ω₂ b <;> simp_all [flipAll]) h1)
  have hmA : MeasurableSet A := by obtain ⟨T, rfl⟩ := hA; exact measurableSet_cylinder_bool F T
  have hmB : MeasurableSet B := by obtain ⟨T, rfl⟩ := hB; exact measurableSet_cylinder_bool F T
  rw [← Set.preimage_inter, hmp.measure_preimage hmA.nullMeasurableSet,
    hmp.measure_preimage hmB.nullMeasurableSet,
    hmp.measure_preimage (hmA.inter hmB).nullMeasurableSet] at h1
  exact h1

private lemma harris_fkg_iUnion_dec {A B : ℕ → Set Config}
    (hA_mono : Monotone A) (hB_mono : Monotone B)
    (hA_cyl : ∀ n, ∃ F : Finset Bond, ∃ T : Set (↥F → Bool), A n = cylinder (α := fun _ : Bond => Bool) F T)
    (hB_cyl : ∀ n, ∃ F : Finset Bond, ∃ T : Set (↥F → Bool), B n = cylinder (α := fun _ : Bond => Bool) F T)
    (hA_dec : ∀ n ω₁ ω₂, (∀ b, ω₁ b ≤ ω₂ b) → ω₂ ∈ A n → ω₁ ∈ A n)
    (hB_dec : ∀ n ω₁ ω₂, (∀ b, ω₁ b ≤ ω₂ b) → ω₂ ∈ B n → ω₁ ∈ B n) :
    P (⋃ n, A n) * P (⋃ n, B n) ≤ P ((⋃ n, A n) ∩ (⋃ n, B n)) := by
  classical
  have hstep : ∀ n, P (A n) * P (B n) ≤ P (A n ∩ B n) := by
    intro n
    obtain ⟨FA, TA, hFA⟩ := hA_cyl n; obtain ⟨FB, TB, hFB⟩ := hB_cyl n
    let F := FA ∪ FB
    exact harris_fkg_cylinder_dec
      ⟨{x | (fun i : FA => x ⟨i.1, Finset.mem_union_left FB i.2⟩) ∈ TA}, by rw [hFA]; ext ω; exact Iff.rfl⟩
      ⟨{x | (fun i : FB => x ⟨i.1, Finset.mem_union_right FA i.2⟩) ∈ TB}, by rw [hFB]; ext ω; exact Iff.rfl⟩
      (hA_dec n) (hB_dec n)
  have hAB_mono : Monotone (fun n => A n ∩ B n) := fun m n hmn =>
    inter_subset_inter (hA_mono hmn) (hB_mono hmn)
  have hAB_eq : (⋃ n, A n ∩ B n) = (⋃ n, A n) ∩ (⋃ n, B n) := by
    ext ω; simp only [mem_iUnion, mem_inter_iff]
    constructor
    · rintro ⟨n, h1, h2⟩; exact ⟨⟨n, h1⟩, ⟨n, h2⟩⟩
    · rintro ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
      exact ⟨max m n, hA_mono (le_max_left m n) hm, hB_mono (le_max_right m n) hn⟩
  have hmul : Tendsto (fun n => P (A n) * P (B n)) atTop (nhds (P (⋃ n, A n) * P (⋃ n, B n))) :=
    ENNReal.Tendsto.mul (tendsto_measure_iUnion_atTop hA_mono) (Or.inr (measure_ne_top P _))
      (tendsto_measure_iUnion_atTop hB_mono) (Or.inr (measure_ne_top P _))
  exact le_of_tendsto_of_tendsto hmul (hAB_eq ▸ tendsto_measure_iUnion_atTop hAB_mono)
    (Eventually.of_forall hstep)

/-! ### Section 3: Discrete ZMod 2 Homology, Open-Square Separation, Burton-Keane Det, Eulerian Cycles & Dual Boundary -/

private def bondU : Bond → ℤ × ℤ | (_, p) => p

private def bondV : Bond → ℤ × ℤ
  | (false, (u, v)) => (u + 1, v)
  | (true, (u, v)) => (u, v + 1)

private def phi (p : ℤ × ℤ) : ℤ × ℤ := (p.1 + p.2, p.1 - p.2)

private lemma phi_injective : Function.Injective phi := by
  rintro ⟨u₁, v₁⟩ ⟨u₂, v₂⟩ h
  simp only [phi, Prod.mk.injEq] at h
  exact Prod.ext (by omega) (by omega)

private def bondInd (S : Finset Bond) (b : Bond) : ZMod 2 := if b ∈ S then 1 else 0

private def IsClosedChain (S : Finset Bond) : Prop :=
  ∀ u v : ℤ,
    bondInd S (false, (u, v)) + bondInd S (false, (u - 1, v)) +
    bondInd S (true, (u, v)) + bondInd S (true, (u, v - 1)) = 0

private def parity (S : Finset Bond) (p : ℤ × ℤ) : ZMod 2 :=
  ∑ b ∈ S, if b.1 = false ∧ b.2.1 = p.1 ∧ p.2 < b.2.2 then (1 : ZMod 2) else 0

private lemma parity_add_eq_zero (x : ZMod 2) : x + x = 0 := by
  fin_cases x <;> decide

private lemma parity_eq_sum_Ioc (S : Finset Bond) (u v M : ℤ)
    (hM : ∀ b ∈ S, b.2.2 ≤ M) :
    parity S (u, v) = ∑ k ∈ Finset.Ioc v M, bondInd S (false, (u, k)) := by
  unfold parity bondInd
  rw [← Finset.sum_filter]
  have h1 : ∑ k ∈ Finset.Ioc v M, (if (false, (u, k)) ∈ S then (1 : ZMod 2) else 0) =
      ∑ k ∈ (Finset.Ioc v M).filter (fun k => (false, (u, k)) ∈ S), (1 : ZMod 2) := by
    rw [Finset.sum_filter]
  rw [h1]
  refine Finset.sum_bij (fun b _ => b.2.2) ?_ ?_ ?_ ?_
  · intro b hb
    simp only [Finset.mem_filter] at hb ⊢
    rcases b with ⟨t, x, y⟩
    rcases hb with ⟨hbS, rfl, rfl, hvy⟩
    exact ⟨Finset.mem_Ioc.mpr ⟨hvy, hM _ hbS⟩, hbS⟩
  · intro b₁ hb₁ b₂ hb₂ h
    simp only [Finset.mem_filter] at hb₁ hb₂
    rcases b₁ with ⟨t₁, x₁, y₁⟩; rcases b₂ with ⟨t₂, x₂, y₂⟩
    dsimp only at h
    rcases hb₁ with ⟨_, rfl, rfl, _⟩; rcases hb₂ with ⟨_, rfl, rfl, _⟩
    subst h; rfl
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hk
    exact ⟨(false, (u, k)), by simp [hk.1.1, hk.2], rfl⟩
  · intro _ _; rfl

private lemma parity_step_y (S : Finset Bond) (u v : ℤ) :
    parity S (u, v) + parity S (u, v + 1) = bondInd S (false, (u, v + 1)) := by
  let M : ℤ := max (v + 1) (S.sup (fun b => b.2.2.natAbs) : ℕ)
  have hM : ∀ b ∈ S, b.2.2 ≤ M := by
    intro b hb
    have h1 : b.2.2.natAbs ≤ S.sup (fun b : Bond => b.2.2.natAbs) :=
      Finset.le_sup (f := fun b : Bond => b.2.2.natAbs) hb
    have h2 : b.2.2 ≤ (b.2.2.natAbs : ℤ) := Int.le_natAbs
    have h3 : ((b.2.2.natAbs : ℕ) : ℤ) ≤ ((S.sup (fun b : Bond => b.2.2.natAbs) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr h1
    exact (h2.trans h3).trans (le_max_right _ _)
  rw [parity_eq_sum_Ioc S u v M hM, parity_eq_sum_Ioc S u (v + 1) M hM]
  have hIoc : Finset.Ioc v M = insert (v + 1) (Finset.Ioc (v + 1) M) := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]
    have hvM : v + 1 ≤ M := le_max_left _ _
    omega
  rw [hIoc, Finset.sum_insert (by simp), add_assoc, parity_add_eq_zero, add_zero]

private lemma parity_step_x (S : Finset Bond) (hS : IsClosedChain S) (u v : ℤ) :
    parity S (u, v) + parity S (u + 1, v) = bondInd S (true, (u + 1, v)) := by
  let M : ℤ := max (v + 1) ((S.sup (fun b => b.2.2.natAbs) : ℕ) + 1)
  have hM : ∀ b ∈ S, b.2.2 ≤ M := by
    intro b hb
    have h1 : b.2.2.natAbs ≤ S.sup (fun b : Bond => b.2.2.natAbs) :=
      Finset.le_sup (f := fun b : Bond => b.2.2.natAbs) hb
    have h2 : b.2.2 ≤ (b.2.2.natAbs : ℤ) := Int.le_natAbs
    have h3 : ((b.2.2.natAbs : ℕ) : ℤ) ≤ ((S.sup (fun b : Bond => b.2.2.natAbs) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr h1
    have h4 : ((S.sup (fun b : Bond => b.2.2.natAbs) : ℕ) : ℤ) + 1 ≤ M := le_max_right _ _
    omega
  have hM_notMem : (true, (u + 1, M)) ∉ S := by
    intro hm
    have h1 : M.natAbs ≤ S.sup (fun b : Bond => b.2.2.natAbs) :=
      Finset.le_sup (f := fun b : Bond => b.2.2.natAbs) hm
    have h2 : M ≤ (M.natAbs : ℤ) := Int.le_natAbs
    have h3 : ((M.natAbs : ℕ) : ℤ) ≤ ((S.sup (fun b : Bond => b.2.2.natAbs) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr h1
    have h4 : ((S.sup (fun b : Bond => b.2.2.natAbs) : ℕ) : ℤ) + 1 ≤ M := le_max_right _ _
    omega
  rw [parity_eq_sum_Ioc S u v M hM, parity_eq_sum_Ioc S (u + 1) v M hM]
  have hzero : ∑ k ∈ Finset.Ioc v M,
      (bondInd S (false, (u + 1, k)) + bondInd S (false, (u, k)) +
       bondInd S (true, (u + 1, k)) + bondInd S (true, (u + 1, k - 1))) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    simpa [add_sub_cancel_right] using hS (u + 1) k
  have htele : ∀ (n : ℕ) (f : ℤ → ZMod 2),
      ∑ k ∈ Finset.Ioc v (v + n), (f k + f (k - 1)) = f (v + n) + f v := by
    intro n f
    induction n with
    | zero => simp [parity_add_eq_zero]
    | succ n ih =>
      have hI : Finset.Ioc v (v + ↑(n + 1)) = insert (v + ↑(n + 1)) (Finset.Ioc v (v + ↑n)) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), ih]
      have hsub : v + (↑(n + 1) : ℤ) - 1 = v + ↑n := by omega
      rw [hsub]
      calc f (v + ↑(n + 1)) + f (v + ↑n) + (f (v + ↑n) + f v)
          = f (v + ↑(n + 1)) + (f (v + ↑n) + f (v + ↑n)) + f v := by ring
        _ = f (v + ↑(n + 1)) + f v := by rw [parity_add_eq_zero, add_zero]
  have hvleM : v ≤ M := by have : v + 1 ≤ M := le_max_left _ _; omega
  obtain ⟨n, hn⟩ : ∃ n : ℕ, M = v + n := ⟨(M - v).toNat, by omega⟩
  have htele' := htele n (fun k => bondInd S (true, (u + 1, k)))
  rw [← hn] at htele'
  have hsum_split :
      (∑ k ∈ Finset.Ioc v M, bondInd S (false, (u + 1, k))) +
      (∑ k ∈ Finset.Ioc v M, bondInd S (false, (u, k))) +
      (bondInd S (true, (u + 1, M)) + bondInd S (true, (u + 1, v))) = 0 := by
    rw [← htele', ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    simpa [add_assoc] using hzero
  have hM0 : bondInd S (true, (u + 1, M)) = 0 := by simp [bondInd, hM_notMem]
  rw [hM0, zero_add] at hsum_split
  exact (by decide : ∀ a b c : ZMod 2, a + b + c = 0 → b + a = c) _ _ _ hsum_split

private lemma parity_eq_zero_of_outside (S : Finset Bond) (hS : IsClosedChain S)
    (M : ℤ) (hM : ∀ b ∈ S, |b.2.1| < M ∧ |b.2.2| < M)
    (p : ℤ × ℤ) (hp : M ≤ |p.1| ∨ M ≤ |p.2|) :
    parity S p = 0 := by
  rcases hp with hpx | hpy
  · unfold parity
    refine Finset.sum_eq_zero fun b hb => ?_
    have := (hM b hb).1
    split_ifs with h
    · exfalso; rw [h.2.1] at this; omega
    · rfl
  · by_cases hpos : M ≤ p.2
    · unfold parity
      refine Finset.sum_eq_zero fun b hb => ?_
      have h1 := (abs_lt.mp (hM b hb).2).2
      split_ifs with h
      · exfalso; omega
      · rfl
    · have hneg : p.2 ≤ -M := by
        rcases le_or_gt 0 p.2 with h0 | h0
        · rw [abs_of_nonneg h0] at hpy; exact absurd hpy hpos
        · rw [abs_of_neg h0] at hpy; omega
      have hnoV : ∀ x : ℤ, bondInd S (true, (x, p.2)) = 0 := by
        intro x
        have : (true, (x, p.2)) ∉ S := by
          intro hm; have h1 := (abs_lt.mp (hM _ hm).2).1; dsimp only at h1; omega
        simp [bondInd, this]
      have hstep : ∀ z : ℤ, parity S (z + 1, p.2) = parity S (z, p.2) := by
        intro z
        have h := parity_step_x S hS z p.2
        rw [hnoV (z + 1)] at h
        exact (by decide : ∀ a b : ZMod 2, a + b = 0 → b = a) _ _ h
      have hconst_add : ∀ (a : ℤ) (k : ℕ), parity S (a + k, p.2) = parity S (a, p.2) := by
        intro a k
        induction k with
        | zero => simp
        | succ k ih =>
          have : a + (↑(k + 1) : ℤ) = (a + ↑k) + 1 := by omega
          rw [this, hstep, ih]
      have hconst : parity S (p.1, p.2) = parity S (M, p.2) := by
        by_cases hxM : M ≤ p.1
        · obtain ⟨k, hk⟩ : ∃ k : ℕ, p.1 = M + k := ⟨(p.1 - M).toNat, by omega⟩
          rw [hk, hconst_add]
        · obtain ⟨k, hk⟩ : ∃ k : ℕ, M = p.1 + k := ⟨(M - p.1).toNat, by omega⟩
          rw [hk, hconst_add]
      rw [show p = (p.1, p.2) from rfl, hconst]
      unfold parity
      refine Finset.sum_eq_zero fun b hb => ?_
      have h1 := (abs_lt.mp (hM b hb).1).2
      split_ifs with h
      · exfalso; dsimp only at h; omega
      · rfl

private def bondSeg (b : Bond) : Set (ℝ × ℝ) :=
  match b with
  | (false, (u, v)) => {q | (u : ℝ) ≤ q.1 ∧ q.1 ≤ (u : ℝ) + 1 ∧ q.2 = (v : ℝ)}
  | (true, (u, v)) => {q | q.1 = (u : ℝ) ∧ (v : ℝ) ≤ q.2 ∧ q.2 ≤ (v : ℝ) + 1}

private def chainDrawing (S : Finset Bond) : Set (ℝ × ℝ) := ⋃ b ∈ S, bondSeg b

private noncomputable def sideVal (S : Finset Bond) (q : ℝ × ℝ) : ZMod 2 :=
  parity S (⌊q.1⌋, ⌊q.2⌋)

private lemma parity_eq_of_notMem_H (S : Finset Bond) (u v : ℤ) (h : (false, (u, v)) ∉ S) :
    parity S (u, v - 1) = parity S (u, v) := by
  have hstep := parity_step_y S u (v - 1)
  have hv : v - 1 + 1 = v := by omega
  rw [hv] at hstep
  have h0 : bondInd S (false, (u, v)) = 0 := by simp [bondInd, h]
  rw [h0] at hstep
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hstep

private lemma parity_eq_of_notMem_V (S : Finset Bond) (hS : IsClosedChain S) (u v : ℤ)
    (h : (true, (u, v)) ∉ S) :
    parity S (u - 1, v) = parity S (u, v) := by
  have hstep := parity_step_x S hS (u - 1) v
  have hu : u - 1 + 1 = u := by omega
  rw [hu] at hstep
  have h0 : bondInd S (true, (u, v)) = 0 := by simp [bondInd, h]
  rw [h0] at hstep
  exact (by decide : ∀ a b : ZMod 2, a + b = 0 → a = b) _ _ hstep

private lemma isOpen_sideVal_inter (S : Finset Bond) (hS : IsClosedChain S) (c : ZMod 2) :
    IsOpen ({q : ℝ × ℝ | q ∉ chainDrawing S ∧ sideVal S q = c}) := by
  rw [Metric.isOpen_iff]
  rintro ⟨x, y⟩ ⟨hnot, hval⟩
  have h1d : ∀ r : ℝ, ∃ ε : ℝ, 0 < ε ∧ ∀ r' : ℝ, |r' - r| < ε →
      ⌊r'⌋ = ⌊r⌋ ∨ (r = (⌊r⌋ : ℝ) ∧ ⌊r'⌋ = ⌊r⌋ - 1) := by
    intro r
    by_cases hint : r = (⌊r⌋ : ℝ)
    · refine ⟨1 / 2, by norm_num, fun r' hr' => ?_⟩
      rw [abs_lt] at hr'
      by_cases hge : (⌊r⌋ : ℝ) ≤ r'
      · left; exact Int.floor_eq_iff.mpr ⟨hge, by linarith⟩
      · right; push Not at hge
        refine ⟨hint, Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩⟩
    · have hlt1 : (⌊r⌋ : ℝ) < r := lt_of_le_of_ne (Int.floor_le r) (Ne.symm hint)
      have hlt2 : r < (⌊r⌋ : ℝ) + 1 := Int.lt_floor_add_one r
      refine ⟨min (r - ⌊r⌋) ((⌊r⌋ : ℝ) + 1 - r), lt_min (by linarith) (by linarith), fun r' hr' => ?_⟩
      rw [abs_lt] at hr'; left
      exact Int.floor_eq_iff.mpr ⟨by linarith [min_le_left (r - ⌊r⌋) ((⌊r⌋ : ℝ) + 1 - r)],
        by linarith [min_le_right (r - ⌊r⌋) ((⌊r⌋ : ℝ) + 1 - r)]⟩
  obtain ⟨εx, hεx, hx⟩ := h1d x
  obtain ⟨εy, hεy, hy⟩ := h1d y
  have hclosed : IsClosed (chainDrawing S) := by
    refine S.finite_toSet.isClosed_biUnion fun b _ => ?_
    rcases b with ⟨(_ | _), u, v⟩
    · have : bondSeg (false, (u, v)) = Set.Icc (u : ℝ) ((u : ℝ) + 1) ×ˢ {(v : ℝ)} := by
        ext ⟨a, b⟩; simp [bondSeg, and_assoc]
      rw [this]; exact isClosed_Icc.prod isClosed_singleton
    · have : bondSeg (true, (u, v)) = {(u : ℝ)} ×ˢ Set.Icc (v : ℝ) ((v : ℝ) + 1) := by
        ext ⟨a, b⟩; simp [bondSeg]
      rw [this]; exact isClosed_singleton.prod isClosed_Icc
  obtain ⟨εc, hεc, hball⟩ := Metric.isOpen_iff.mp hclosed.isOpen_compl (x, y) hnot
  refine ⟨min (min εx εy) εc, lt_min (lt_min hεx hεy) hεc, ?_⟩
  rintro ⟨x', y'⟩ hdist
  have hdx : |x' - x| < εx := by
    have h1 : dist x' x ≤ dist (x', y') (x, y) := le_max_left _ _
    rw [Real.dist_eq] at h1
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _)))
  have hdy : |y' - y| < εy := by
    have h1 : dist y' y ≤ dist (x', y') (x, y) := le_max_right _ _
    rw [Real.dist_eq] at h1
    exact lt_of_le_of_lt h1 (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _)))
  have hnot' : (x', y') ∉ chainDrawing S :=
    hball (Metric.mem_ball.mpr (lt_of_lt_of_le hdist (min_le_right _ _)))
  refine ⟨hnot', ?_⟩
  rw [← hval]; unfold sideVal
  rcases hx x' hdx with hfx | ⟨hxint, hfx⟩ <;> rcases hy y' hdy with hfy | ⟨hyint, hfy⟩
  · rw [hfx, hfy]
  · rw [hfx, hfy]
    have hnotb : (false, (⌊x⌋, ⌊y⌋)) ∉ S := fun hm =>
      hnot (mem_iUnion₂.mpr ⟨(false, (⌊x⌋, ⌊y⌋)), hm, ⟨Int.floor_le x, (Int.lt_floor_add_one x).le, hyint⟩⟩)
    exact parity_eq_of_notMem_H S ⌊x⌋ ⌊y⌋ hnotb
  · rw [hfx, hfy]
    have hnotb : (true, (⌊x⌋, ⌊y⌋)) ∉ S := fun hm =>
      hnot (mem_iUnion₂.mpr ⟨(true, (⌊x⌋, ⌊y⌋)), hm, ⟨hxint, Int.floor_le y, (Int.lt_floor_add_one y).le⟩⟩)
    exact parity_eq_of_notMem_V S hS ⌊x⌋ ⌊y⌋ hnotb
  · rw [hfx, hfy]
    have hnotH : (false, (⌊x⌋, ⌊y⌋)) ∉ S := fun hm =>
      hnot (mem_iUnion₂.mpr ⟨(false, (⌊x⌋, ⌊y⌋)), hm, ⟨by linarith, by linarith, hyint⟩⟩)
    have hnotV : (true, (⌊x⌋, ⌊y⌋ - 1)) ∉ S := fun hm =>
      hnot (mem_iUnion₂.mpr ⟨(true, (⌊x⌋, ⌊y⌋ - 1)), hm, ⟨hxint, by push_cast; linarith, by push_cast; linarith⟩⟩)
    rw [parity_eq_of_notMem_V S hS ⌊x⌋ (⌊y⌋ - 1) hnotV, parity_eq_of_notMem_H S ⌊x⌋ ⌊y⌋ hnotH]

private lemma surrounds_chainDrawing (S : Finset Bond) (hS : IsClosedChain S)
    (hpar : parity S (0, -1) = 1) :
    ((1 / 4 : ℝ), (-1 / 4 : ℝ)) ∉ chainDrawing S ∧
      Bornology.IsBounded (connectedComponentIn (chainDrawing S)ᶜ ((1 / 4 : ℝ), (-1 / 4 : ℝ))) := by
  have hnot : ((1 / 4 : ℝ), (-1 / 4 : ℝ)) ∉ chainDrawing S := by
    intro hm
    obtain ⟨b, _, hb⟩ := mem_iUnion₂.mp hm
    rcases b with ⟨(_ | _), u, v⟩ <;> simp only [bondSeg, mem_ofPred_eq] at hb
    · have : (-1 / 4 : ℝ) = (v : ℝ) := hb.2.2
      have : (-1 : ℤ) < v := by exact_mod_cast (by linarith : (-1 : ℝ) < (v : ℝ))
      have : v < 0 := by exact_mod_cast (by linarith : (v : ℝ) < 0)
      omega
    · have : (1 / 4 : ℝ) = (u : ℝ) := hb.1
      have : (0 : ℤ) < u := by exact_mod_cast (by linarith : (0 : ℝ) < (u : ℝ))
      have : u < 1 := by exact_mod_cast (by linarith : (u : ℝ) < 1)
      omega
  refine ⟨hnot, ?_⟩
  let U : Set (ℝ × ℝ) := {q | q ∉ chainDrawing S ∧ sideVal S q = 1}
  let V : Set (ℝ × ℝ) := {q | q ∉ chainDrawing S ∧ sideVal S q = 0}
  have hU_open : IsOpen U := isOpen_sideVal_inter S hS 1
  have hV_open : IsOpen V := isOpen_sideVal_inter S hS 0
  have hptU : ((1 / 4 : ℝ), (-1 / 4 : ℝ)) ∈ U := by
    refine ⟨hnot, ?_⟩
    have hf1 : ⌊(1 / 4 : ℝ)⌋ = 0 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    have hf2 : ⌊(-1 / 4 : ℝ)⌋ = -1 := Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
    change parity S (⌊(1 / 4 : ℝ)⌋, ⌊(-1 / 4 : ℝ)⌋) = 1
    rw [hf1, hf2]; exact hpar
  have hsubU : connectedComponentIn (chainDrawing S)ᶜ ((1 / 4 : ℝ), (-1 / 4 : ℝ)) ⊆ U := by
    have hpre : IsPreconnected (connectedComponentIn (chainDrawing S)ᶜ ((1 / 4 : ℝ), (-1 / 4 : ℝ))) :=
      isPreconnected_connectedComponentIn
    have hcov : connectedComponentIn (chainDrawing S)ᶜ ((1 / 4 : ℝ), (-1 / 4 : ℝ)) ⊆ U ∪ V := by
      intro q hq
      have hqc : q ∉ chainDrawing S := connectedComponentIn_subset _ _ hq
      rcases (by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (sideVal S q) with h0 | h1
      · exact Or.inr ⟨hqc, h0⟩
      · exact Or.inl ⟨hqc, h1⟩
    by_contra hnotSub
    obtain ⟨q, hq, hqU⟩ := Set.not_subset.mp hnotSub
    have hqV : q ∈ V := (hcov hq).resolve_left hqU
    obtain ⟨r, _, hrU, hrV⟩ := hpre U V hU_open hV_open hcov
      ⟨((1 / 4 : ℝ), (-1 / 4 : ℝ)), mem_connectedComponentIn hnot, hptU⟩ ⟨q, hq, hqV⟩
    exact absurd (hrU.2.symm.trans hrV.2) (by decide)
  let M : ℤ := (S.sup (fun b : Bond => max b.2.1.natAbs b.2.2.natAbs) : ℕ) + 2
  have hM : ∀ b ∈ S, |b.2.1| < M ∧ |b.2.2| < M := by
    intro b hb
    have h1 : max b.2.1.natAbs b.2.2.natAbs ≤
        S.sup (fun b : Bond => max b.2.1.natAbs b.2.2.natAbs) :=
      Finset.le_sup (f := fun b : Bond => max b.2.1.natAbs b.2.2.natAbs) hb
    have hx1 : |b.2.1| = (b.2.1.natAbs : ℤ) := Int.abs_eq_natAbs _
    have hy1 : |b.2.2| = (b.2.2.natAbs : ℤ) := Int.abs_eq_natAbs _
    have hle1 : b.2.1.natAbs ≤ S.sup (fun b : Bond => max b.2.1.natAbs b.2.2.natAbs) :=
      (le_max_left _ _).trans h1
    have hle2 : b.2.2.natAbs ≤ S.sup (fun b : Bond => max b.2.1.natAbs b.2.2.natAbs) :=
      (le_max_right _ _).trans h1
    omega
  have hU_bdd : Bornology.IsBounded U := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mpr ⟨(M : ℝ) + 2, ?_⟩
    rintro ⟨x, y⟩ ⟨_, hval⟩
    have hin : |⌊x⌋| < M ∧ |⌊y⌋| < M := by
      by_contra hout
      push Not at hout
      have h0 : parity S (⌊x⌋, ⌊y⌋) = 0 := by
        by_cases hx : M ≤ |⌊x⌋|
        · exact parity_eq_zero_of_outside S hS M hM (⌊x⌋, ⌊y⌋) (Or.inl hx)
        · push Not at hx
          exact parity_eq_zero_of_outside S hS M hM (⌊x⌋, ⌊y⌋) (Or.inr (hout hx))
      exact absurd (hval.symm.trans h0) (by decide)
    rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only [Prod.fst_zero, Prod.snd_zero, sub_zero]
    have hx_le : |x| ≤ (M : ℝ) + 2 := by
      have h1 : (⌊x⌋ : ℝ) ≤ x := Int.floor_le x
      have h2 : x < (⌊x⌋ : ℝ) + 1 := Int.lt_floor_add_one x
      have h3 : -(M : ℝ) < (⌊x⌋ : ℝ) := by exact_mod_cast (abs_lt.mp hin.1).1
      have h4 : (⌊x⌋ : ℝ) < (M : ℝ) := by exact_mod_cast (abs_lt.mp hin.1).2
      rw [abs_le]; constructor <;> linarith
    have hy_le : |y| ≤ (M : ℝ) + 2 := by
      have h1 : (⌊y⌋ : ℝ) ≤ y := Int.floor_le y
      have h2 : y < (⌊y⌋ : ℝ) + 1 := Int.lt_floor_add_one y
      have h3 : -(M : ℝ) < (⌊y⌋ : ℝ) := by exact_mod_cast (abs_lt.mp hin.2).1
      have h4 : (⌊y⌋ : ℝ) < (M : ℝ) := by exact_mod_cast (abs_lt.mp hin.2).2
      rw [abs_le]; constructor <;> linarith
    exact max_le hx_le hy_le
  exact hU_bdd.subset hsubU

private def ReachAvoid {V : Type*} (G : SimpleGraph V) (v x y : V) : Prop :=
  x ≠ v ∧ y ≠ v ∧ ∃ p : G.Walk x y, v ∉ p.support

private lemma reachAvoid_refl {V : Type*} (G : SimpleGraph V) {v x : V} (hx : x ≠ v) :
    ReachAvoid G v x x :=
  ⟨hx, hx, SimpleGraph.Walk.nil, by simp [hx.symm]⟩

private lemma reachAvoid_symm {V : Type*} (G : SimpleGraph V) {v x y : V}
    (h : ReachAvoid G v x y) : ReachAvoid G v y x := by
  obtain ⟨hx, hy, p, hp⟩ := h
  exact ⟨hy, hx, p.reverse, by simpa [SimpleGraph.Walk.support_reverse] using hp⟩

private lemma reachAvoid_trans {V : Type*} (G : SimpleGraph V) {v x y z : V}
    (h1 : ReachAvoid G v x y) (h2 : ReachAvoid G v y z) : ReachAvoid G v x z := by
  obtain ⟨hx, _, p, hp⟩ := h1
  obtain ⟨_, hz, q, hq⟩ := h2
  refine ⟨hx, hz, p.append q, ?_⟩
  intro hv
  rw [SimpleGraph.Walk.support_append, List.mem_append] at hv
  rcases hv with h | h
  · exact hp h
  · exact hq (List.mem_of_mem_tail h)

private lemma reachAvoid_via_split {V : Type*} [DecidableEq V] (G : SimpleGraph V) {u v a : V}
    (huv : u ≠ v) (hau : a ≠ u) (hreach : G.Reachable u a) (hno : ¬ ReachAvoid G v u a) :
    ReachAvoid G u v a := by
  obtain ⟨p⟩ := hreach
  let p' := p.toPath
  have hv_in : v ∈ p'.1.support := by
    by_contra hnv
    have hav : a ≠ v := fun h => hnv (h ▸ SimpleGraph.Walk.end_mem_support p'.1)
    exact hno ⟨huv, hav, p'.1, hnv⟩
  let q := p'.1.dropUntil v hv_in
  refine ⟨huv.symm, hau, q, ?_⟩
  intro huq
  have hnodup := p'.2.support_nodup
  have hspec := SimpleGraph.Walk.take_spec p'.1 hv_in
  have hsupp : p'.1.support = (p'.1.takeUntil v hv_in).support ++ q.support.tail := by
    rw [← SimpleGraph.Walk.support_append, hspec]
  have hu_left : u ∈ (p'.1.takeUntil v hv_in).support := SimpleGraph.Walk.start_mem_support _
  have hu_right : u ∈ q.support.tail := by
    have hq_cons : v :: q.support.tail = q.support := SimpleGraph.Walk.cons_tail_support q
    rw [← hq_cons, List.mem_cons] at huq
    exact huq.resolve_left huv
  rw [hsupp, List.nodup_append] at hnodup
  exact hnodup.2.2 u hu_left u hu_right rfl

private def IsTrif {V : Type*} (G : SimpleGraph V) (B : Finset V) (v : V) : Prop :=
  ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B,
    G.Reachable v b₁ ∧ G.Reachable v b₂ ∧ G.Reachable v b₃ ∧
    b₁ ≠ v ∧ b₂ ≠ v ∧ b₃ ≠ v ∧
    ¬ ReachAvoid G v b₁ b₂ ∧ ¬ ReachAvoid G v b₁ b₃ ∧ ¬ ReachAvoid G v b₂ b₃

private lemma burton_keane_det {V : Type*} [DecidableEq V] (G : SimpleGraph V) :
    ∀ (n : ℕ) (B T : Finset V), T.card = n → (∀ v ∈ T, IsTrif G B v) →
      T.Nonempty → T.card + 2 ≤ B.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro B T hTn hT hTne
    classical
    obtain ⟨v, hvT⟩ := hTne
    obtain ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, _, _, _, hne₁, hne₂, hne₃, h12, h13, h23⟩ := hT v hvT
    let B' : Finset V := B.erase v
    let comp (x : V) : Finset V := B'.filter (fun y => ReachAvoid G v x y)
    let comps : Finset (Finset V) := B'.image comp
    have hcomp_self : ∀ x ∈ B', x ∈ comp x := fun x hx =>
      Finset.mem_filter.mpr ⟨hx, reachAvoid_refl G (Finset.mem_erase.mp hx).1⟩
    have hcomp_eq_or_disj : ∀ x ∈ B', ∀ y ∈ B', comp x = comp y ∨ Disjoint (comp x) (comp y) := by
      intro x _ y _
      by_cases h : ReachAvoid G v x y
      · left; ext z; simp only [comp, Finset.mem_filter]
        exact and_congr_right fun _ =>
          ⟨fun hxz => reachAvoid_trans G (reachAvoid_symm G h) hxz,
           fun hyz => reachAvoid_trans G h hyz⟩
      · right; rw [Finset.disjoint_left]
        intro z hzx hzy
        exact h (reachAvoid_trans G (Finset.mem_filter.mp hzx).2
          (reachAvoid_symm G (Finset.mem_filter.mp hzy).2))
    have hcomps_disj : (comps : Set (Finset V)).PairwiseDisjoint id := by
      intro C₁ hC₁ C₂ hC₂ hne
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC₁
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hC₂
      exact (hcomp_eq_or_disj x hx y hy).resolve_left hne
    have hcomps_sum : ∑ C ∈ comps, C.card = B'.card := by
      have hbi : (comps.biUnion id).card = ∑ C ∈ comps, C.card := by
        simpa using Finset.card_biUnion hcomps_disj
      rw [← hbi]; congr 1
      ext z; simp only [Finset.mem_biUnion, id_eq, comps, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨_, _, rfl⟩, hz⟩ => (Finset.mem_filter.mp hz).1,
        fun hz => ⟨comp z, ⟨z, hz, rfl⟩, hcomp_self z hz⟩⟩
    have hb₁' : b₁ ∈ B' := Finset.mem_erase.mpr ⟨hne₁, hb₁⟩
    have hb₂' : b₂ ∈ B' := Finset.mem_erase.mpr ⟨hne₂, hb₂⟩
    have hb₃' : b₃ ∈ B' := Finset.mem_erase.mpr ⟨hne₃, hb₃⟩
    have hneq12 : comp b₁ ≠ comp b₂ := fun h => h12 (Finset.mem_filter.mp (h ▸ hcomp_self b₂ hb₂')).2
    have hneq13 : comp b₁ ≠ comp b₃ := fun h => h13 (Finset.mem_filter.mp (h ▸ hcomp_self b₃ hb₃')).2
    have hneq23 : comp b₂ ≠ comp b₃ := fun h => h23 (Finset.mem_filter.mp (h ▸ hcomp_self b₃ hb₃')).2
    have h3comps : 3 ≤ comps.card := by
      have hsub : ({comp b₁, comp b₂, comp b₃} : Finset (Finset V)) ⊆ comps := by
        intro C hC; simp only [Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with rfl | rfl | rfl
        · exact Finset.mem_image_of_mem comp hb₁'
        · exact Finset.mem_image_of_mem comp hb₂'
        · exact Finset.mem_image_of_mem comp hb₃'
      have hcard3 : ({comp b₁, comp b₂, comp b₃} : Finset (Finset V)).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hneq12, hneq13]),
            Finset.card_insert_of_notMem (by simp [hneq23]), Finset.card_singleton]
      exact hcard3 ▸ Finset.card_le_card hsub
    let TC (C : Finset V) : Finset V := (T.erase v).filter (fun u => ∃ b ∈ C, ReachAvoid G v u b)
    have hmem_some : ∀ u ∈ T.erase v, ∃ C ∈ comps, u ∈ TC C := by
      intro u hu
      have huv : u ≠ v := (Finset.mem_erase.mp hu).1
      have huT : u ∈ T := (Finset.mem_erase.mp hu).2
      obtain ⟨a₁, ha₁, a₂, ha₂, _, _, hur₁, hur₂, _, hnu₁, hnu₂, _, ha12, _, _⟩ := hT u huT
      have hatmost1 : ReachAvoid G v u a₁ ∨ ReachAvoid G v u a₂ := by
        by_contra hboth; push Not at hboth
        exact ha12 (reachAvoid_trans G
          (reachAvoid_symm G (reachAvoid_via_split G huv hnu₁ hur₁ hboth.1))
          (reachAvoid_via_split G huv hnu₂ hur₂ hboth.2))
      have hex : ∃ a ∈ B', ReachAvoid G v u a := by
        rcases hatmost1 with h | h
        · exact ⟨a₁, Finset.mem_erase.mpr ⟨h.2.1, ha₁⟩, h⟩
        · exact ⟨a₂, Finset.mem_erase.mpr ⟨h.2.1, ha₂⟩, h⟩
      obtain ⟨a, haB', hua⟩ := hex
      exact ⟨comp a, Finset.mem_image_of_mem comp haB',
        Finset.mem_filter.mpr ⟨hu, a, hcomp_self a haB', hua⟩⟩
    have hTC_trif : ∀ C ∈ comps, ∀ u ∈ TC C, IsTrif G (insert v C) u := by
      intro C hC u hu
      obtain ⟨xC, _, rfl⟩ := Finset.mem_image.mp hC
      obtain ⟨hu', bC, hbC, hubC⟩ := Finset.mem_filter.mp hu
      have huv : u ≠ v := (Finset.mem_erase.mp hu').1
      have huT : u ∈ T := (Finset.mem_erase.mp hu').2
      obtain ⟨a₁, ha₁, a₂, ha₂, a₃, ha₃, hur₁, hur₂, hur₃, hnu₁, hnu₂, hnu₃, ha12, ha13, ha23⟩ := hT u huT
      have hout : ∀ a ∈ B, a ∉ comp xC → ¬ ReachAvoid G v u a := by
        intro a ha hna hua; apply hna
        exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hua.2.1, ha⟩,
          reachAvoid_trans G (Finset.mem_filter.mp hbC).2
            (reachAvoid_trans G (reachAvoid_symm G hubC) hua)⟩
      let f (a : V) : V := if a ∈ comp xC then a else v
      have hf_mem : ∀ a, f a ∈ insert v (comp xC) := fun a => by
        dsimp [f]; split_ifs with h
        · exact Finset.mem_insert_of_mem h
        · exact Finset.mem_insert_self v _
      have hf_eqv : ∀ a ∈ B, G.Reachable u a → a ≠ u →
          G.Reachable u (f a) ∧ f a ≠ u ∧ ReachAvoid G u (f a) a := by
        intro a ha hra hau; dsimp [f]; split_ifs with h
        · exact ⟨hra, hau, reachAvoid_refl G hau⟩
        · have hv := reachAvoid_via_split G huv hau hra (hout a ha h)
          have hruv : G.Reachable u v := by
            obtain ⟨_, _, p, _⟩ := hv
            exact hra.trans p.reverse.reachable
          exact ⟨hruv, huv.symm, hv⟩
      obtain ⟨hr1', hne1', heq1⟩ := hf_eqv a₁ ha₁ hur₁ hnu₁
      obtain ⟨hr2', hne2', heq2⟩ := hf_eqv a₂ ha₂ hur₂ hnu₂
      obtain ⟨hr3', hne3', heq3⟩ := hf_eqv a₃ ha₃ hur₃ hnu₃
      refine ⟨f a₁, hf_mem a₁, f a₂, hf_mem a₂, f a₃, hf_mem a₃, hr1', hr2', hr3', hne1', hne2', hne3',
        fun h => ha12 (reachAvoid_trans G (reachAvoid_symm G heq1) (reachAvoid_trans G h heq2)),
        fun h => ha13 (reachAvoid_trans G (reachAvoid_symm G heq1) (reachAvoid_trans G h heq3)),
        fun h => ha23 (reachAvoid_trans G (reachAvoid_symm G heq2) (reachAvoid_trans G h heq3))⟩
    have hTC_le : ∀ C ∈ comps, (TC C).card + 1 ≤ C.card := by
      intro C hC
      by_cases hne : (TC C).Nonempty
      · have hlt : (TC C).card < n := by
          rw [← hTn]
          exact lt_of_le_of_lt (Finset.card_le_card (Finset.filter_subset _ _))
            (Finset.card_erase_lt_of_mem hvT)
        have hih := ih (TC C).card hlt (insert v C) (TC C) rfl (hTC_trif C hC) hne
        have hvnotC : v ∉ C := by
          obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hC
          intro hv; exact (Finset.mem_erase.mp (Finset.mem_filter.mp hv).1).1 rfl
        rw [Finset.card_insert_of_notMem hvnotC] at hih; omega
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty]
        obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hC
        exact Finset.card_pos.mpr ⟨x, hcomp_self x hx⟩
    have hT_sub : T.erase v ⊆ comps.biUnion TC := fun u hu => by
      obtain ⟨C, hC, huC⟩ := hmem_some u hu; exact Finset.mem_biUnion.mpr ⟨C, hC, huC⟩
    have hcard_er : (T.erase v).card ≤ ∑ C ∈ comps, (TC C).card :=
      (Finset.card_le_card hT_sub).trans Finset.card_biUnion_le
    have hsum_le : (∑ C ∈ comps, (TC C).card) + comps.card ≤ ∑ C ∈ comps, C.card := by
      have h1 : ∑ C ∈ comps, ((TC C).card + 1) ≤ ∑ C ∈ comps, C.card :=
        Finset.sum_le_sum fun C hC => hTC_le C hC
      rwa [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one] at h1
    have hB'_le : B'.card ≤ B.card := Finset.card_erase_le
    have hT_card : T.card = (T.erase v).card + 1 := (Finset.card_erase_add_one hvT).symm
    omega

private def chainGraph (S : Finset Bond) : SimpleGraph (ℤ × ℤ) where
  Adj p q := ∃ b ∈ S, (bondU b = p ∧ bondV b = q) ∨ (bondU b = q ∧ bondV b = p)
  symm := ⟨fun _ _ ⟨b, hb, h⟩ => h.elim (fun h => ⟨b, hb, Or.inr h⟩) (fun h => ⟨b, hb, Or.inl h⟩)⟩
  loopless := ⟨fun p ⟨b, _, h⟩ => by
    rcases p with ⟨px, py⟩
    rcases b with ⟨(_ | _), u, v⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [bondU, bondV, Prod.mk.injEq] at h1 h2 <;> omega⟩

private def edgeBond (p q : ℤ × ℤ) : Bond :=
  if q = (p.1 + 1, p.2) then (false, p)
  else if p = (q.1 + 1, q.2) then (false, q)
  else if q = (p.1, p.2 + 1) then (true, p)
  else (true, q)

private lemma edgeBond_eq_of_endpoints {b : Bond} {p q : ℤ × ℤ}
    (h : (bondU b = p ∧ bondV b = q) ∨ (bondU b = q ∧ bondV b = p)) :
    edgeBond p q = b := by
  rcases b with ⟨(_ | _), u, v⟩ <;> rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [edgeBond, bondU, bondV]
  · simp only [edgeBond, bondU, bondV, Prod.mk.injEq]; split_ifs <;> first | omega | rfl
  · simp only [edgeBond, bondU, bondV, Prod.mk.injEq]; split_ifs <;> first | omega | rfl
  · simp only [edgeBond, bondU, bondV, Prod.mk.injEq]; split_ifs <;> first | omega | rfl

private lemma edgeBond_mem {S : Finset Bond} {p q : ℤ × ℤ} (h : (chainGraph S).Adj p q) :
    edgeBond p q ∈ S := by
  obtain ⟨b, hb, hbpq⟩ := h; rwa [edgeBond_eq_of_endpoints hbpq]

private def walkBonds {S : Finset Bond} : ∀ {p q : ℤ × ℤ}, (chainGraph S).Walk p q → Finset Bond
  | _, _, .nil => ∅
  | p, _, @SimpleGraph.Walk.cons _ _ _ r _ _ w => insert (edgeBond p r) (walkBonds w)

private lemma walkBonds_subset {S : Finset Bond} {p q : ℤ × ℤ} (w : (chainGraph S).Walk p q) :
    walkBonds w ⊆ S := by
  induction w with
  | nil => simp [walkBonds]
  | cons h _ ih => exact Finset.insert_subset (edgeBond_mem h) ih

private lemma closedChain_exists_other_bond {S : Finset Bond} (hS : IsClosedChain S)
    {p : ℤ × ℤ} {b : Bond} (hb : b ∈ S) (hp : bondU b = p ∨ bondV b = p) :
    ∃ b' ∈ S, b' ≠ b ∧ (bondU b' = p ∨ bondV b' = p) := by
  rcases p with ⟨u, v⟩
  have hdeg := hS u v
  let b1 : Bond := (false, (u, v))
  let b2 : Bond := (false, (u - 1, v))
  let b3 : Bond := (true, (u, v))
  let b4 : Bond := (true, (u, v - 1))
  have hb_in : b = b1 ∨ b = b2 ∨ b = b3 ∨ b = b4 := by
    rcases b with ⟨(_ | _), x, y⟩ <;> rcases hp with h | h <;>
      simp only [bondU, bondV, Prod.mk.injEq] at h
    · left; exact Prod.ext rfl (Prod.ext h.1 h.2)
    · right; left; exact Prod.ext rfl (Prod.ext (show x = u - 1 by omega) h.2)
    · right; right; left; exact Prod.ext rfl (Prod.ext h.1 h.2)
    · right; right; right; exact Prod.ext rfl (Prod.ext h.1 (show y = v - 1 by omega))
  by_contra hnone; push Not at hnone
  have hnot_other : ∀ b' ∈ ({b1, b2, b3, b4} : Finset Bond), b' ≠ b → b' ∉ S := by
    intro b' hb' hne hm
    have hp' : bondU b' = (u, v) ∨ bondV b' = (u, v) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb'
      rcases hb' with rfl | rfl | rfl | rfl <;> simp [b1, b2, b3, b4, bondU, bondV]
    rcases hp' with h | h
    · exact (hnone b' hm hne).1 h
    · exact (hnone b' hm hne).2 h
  have h12 : b1 ≠ b2 := fun h => by have := congrArg (fun z : Bond => z.2.1) h; dsimp [b1, b2] at this; omega
  have h13 : b1 ≠ b3 := by simp [b1, b3]
  have h14 : b1 ≠ b4 := by simp [b1, b4]
  have h23 : b2 ≠ b3 := by simp [b2, b3]
  have h24 : b2 ≠ b4 := by simp [b2, b4]
  have h34 : b3 ≠ b4 := fun h => by have := congrArg (fun z : Bond => z.2.2) h; dsimp [b3, b4] at this; omega
  rcases hb_in with rfl | rfl | rfl | rfl
  · have h2 := hnot_other b2 (by simp) h12.symm
    have h3 := hnot_other b3 (by simp) h13.symm
    have h4 := hnot_other b4 (by simp) h14.symm
    simp only [bondInd, b1, b2, b3, b4] at hdeg hb h2 h3 h4; simp [hb, h2, h3, h4] at hdeg
  · have h1 := hnot_other b1 (by simp) h12
    have h3 := hnot_other b3 (by simp) h23.symm
    have h4 := hnot_other b4 (by simp) h24.symm
    simp only [bondInd, b1, b2, b3, b4] at hdeg hb h1 h3 h4; simp [hb, h1, h3, h4] at hdeg
  · have h1 := hnot_other b1 (by simp) h13
    have h2 := hnot_other b2 (by simp) h23
    have h4 := hnot_other b4 (by simp) h34.symm
    simp only [bondInd, b1, b2, b3, b4] at hdeg hb h1 h2 h4; simp [hb, h1, h2, h4] at hdeg
  · have h1 := hnot_other b1 (by simp) h14
    have h2 := hnot_other b2 (by simp) h24
    have h3 := hnot_other b3 (by simp) h34
    simp only [bondInd, b1, b2, b3, b4] at hdeg hb h1 h2 h3; simp [hb, h1, h2, h3] at hdeg

private lemma walkBonds_boundary {S : Finset Bond} {a b : ℤ × ℤ} (t : (chainGraph S).Walk a b)
    (hnd : t.edges.Nodup) (u v : ℤ) :
    bondInd (walkBonds t) (false, (u, v)) + bondInd (walkBonds t) (false, (u - 1, v)) +
    bondInd (walkBonds t) (true, (u, v)) + bondInd (walkBonds t) (true, (u, v - 1)) =
    (if (u, v) = a then (1 : ZMod 2) else 0) + (if (u, v) = b then 1 else 0) := by
  induction t with
  | nil =>
    simp only [walkBonds, bondInd, Finset.notMem_empty, ↓reduceIte, add_zero]
    split_ifs <;> decide
  | @cons a c b hadj t' ih =>
    rw [SimpleGraph.Walk.edges_cons, List.nodup_cons] at hnd
    have hnotmem : edgeBond a c ∉ walkBonds t' := by
      intro hm
      have hmem_edges : ∀ {x y : ℤ × ℤ} (w0 : (chainGraph S).Walk x y) {e : Bond},
          e ∈ walkBonds w0 → s(bondU e, bondV e) ∈ w0.edges := by
        intro x y w0
        induction w0 with
        | nil => intro e he; simp [walkBonds] at he
        | @cons x1 x2 y1 h0 w1 ih1 =>
          intro e he
          simp only [walkBonds, Finset.mem_insert] at he
          rcases he with rfl | he1
          · rw [SimpleGraph.Walk.edges_cons, List.mem_cons]; left
            obtain ⟨b0, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h0
            · rw [edgeBond_eq_of_endpoints (Or.inl ⟨rfl, rfl⟩)]
            · rw [edgeBond_eq_of_endpoints (Or.inr ⟨rfl, rfl⟩), Sym2.eq_swap]
          · rw [SimpleGraph.Walk.edges_cons, List.mem_cons]; exact Or.inr (ih1 he1)
      have hs := hmem_edges t' hm
      obtain ⟨b0, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hadj
      · rw [edgeBond_eq_of_endpoints (Or.inl ⟨rfl, rfl⟩)] at hs; exact hnd.1 hs
      · rw [edgeBond_eq_of_endpoints (Or.inr ⟨rfl, rfl⟩)] at hs; rw [Sym2.eq_swap] at hs; exact hnd.1 hs
    have hind_ins : ∀ e : Bond,
        bondInd (insert (edgeBond a c) (walkBonds t')) e =
          bondInd (walkBonds t') e + if e = edgeBond a c then 1 else 0 := by
      intro e; by_cases he : e = edgeBond a c
      · subst he; simp [bondInd, hnotmem]
      · simp [bondInd, he]
    simp only [walkBonds, hind_ins]
    have hih := ih hnd.2
    have hcontrib :
        (if (false, (u, v)) = edgeBond a c then (1 : ZMod 2) else 0) +
        (if (false, (u - 1, v)) = edgeBond a c then 1 else 0) +
        (if (true, (u, v)) = edgeBond a c then 1 else 0) +
        (if (true, (u, v - 1)) = edgeBond a c then 1 else 0) =
        (if (u, v) = a then (1 : ZMod 2) else 0) + (if (u, v) = c then 1 else 0) := by
      obtain ⟨⟨(_ | _), x, y⟩, _, hbp⟩ := hadj
      · rcases hbp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [edgeBond_eq_of_endpoints (Or.inl ⟨rfl, rfl⟩)]
          simp only [bondU, bondV, Prod.mk.injEq, reduceCtorEq, false_and, true_and, ↓reduceIte]
          split_ifs <;> first | omega | rfl
        · rw [edgeBond_eq_of_endpoints (Or.inr ⟨rfl, rfl⟩)]
          simp only [bondU, bondV, Prod.mk.injEq, reduceCtorEq, false_and, true_and, ↓reduceIte]
          split_ifs <;> first | omega | rfl
      · rcases hbp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [edgeBond_eq_of_endpoints (Or.inl ⟨rfl, rfl⟩)]
          simp only [bondU, bondV, Prod.mk.injEq, reduceCtorEq, false_and, true_and, ↓reduceIte]
          split_ifs <;> first | omega | rfl
        · rw [edgeBond_eq_of_endpoints (Or.inr ⟨rfl, rfl⟩)]
          simp only [bondU, bondV, Prod.mk.injEq, reduceCtorEq, false_and, true_and, ↓reduceIte]
          split_ifs <;> first | omega | rfl
    have hlin : ∀ A B C D a1 a2 a3 a4 : ZMod 2,
        (A + a1) + (B + a2) + (C + a3) + (D + a4) =
          (A + B + C + D) + (a1 + a2 + a3 + a4) := fun _ _ _ _ _ _ _ _ => by ring
    rw [hlin, hih, hcontrib]
    exact (by decide : ∀ x y z : ZMod 2, (y + z) + (x + y) = x + z) _ _ _

private lemma closedChain_exists_cycle {S : Finset Bond} (hS : IsClosedChain S) (hSne : S.Nonempty) :
    ∃ (v : ℤ × ℤ) (w : (chainGraph S).Walk v v), w.IsCycle ∧
      IsClosedChain (walkBonds w) ∧ (walkBonds w).Nonempty := by
  classical
  let VS : Finset (ℤ × ℤ) := S.image bondU ∪ S.image bondV
  have hpath_len : ∀ {p q : ℤ × ℤ} (w : (chainGraph S).Walk p q),
      w.IsPath → w.length ≤ VS.card := by
    intro p q w hw
    by_cases h0 : w.length = 0
    · omega
    · have hsub : w.support.toFinset ⊆ VS := by
        intro x hx
        have hxs := List.mem_toFinset.mp hx
        have hinc : ∃ y, (chainGraph S).Adj x y := by
          cases w with
          | nil => simp at h0
          | cons hadj w' =>
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hxs
            rcases hxs with rfl | hxs'
            · exact ⟨_, hadj⟩
            · have haux : ∀ {a b : ℤ × ℤ} (u : (chainGraph S).Walk a b),
                  x ∈ u.support → (∃ z, (chainGraph S).Adj a z) → ∃ y, (chainGraph S).Adj x y := by
                intro a b u
                induction u with
                | nil => intro hx0 h; simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hx0; rwa [hx0]
                | cons h1 u' ih =>
                  intro hx0 _; simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hx0
                  rcases hx0 with rfl | hx1
                  · exact ⟨_, h1⟩
                  · exact ih hx1 ⟨_, h1.symm⟩
              exact haux w' hxs' ⟨_, hadj.symm⟩
        obtain ⟨y, b, hb, ⟨rfl, _⟩ | ⟨_, rfl⟩⟩ := hinc
        · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hb)
        · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hb)
      have hcard := Finset.card_le_card hsub
      rw [List.toFinset_card_of_nodup hw.support_nodup, SimpleGraph.Walk.length_support] at hcard; omega
  have hex1 : ∃ (k : ℕ), 1 ≤ k ∧ ∃ (p q : ℤ × ℤ) (w : (chainGraph S).Walk p q), w.IsPath ∧ w.length = k := by
    obtain ⟨b, hb⟩ := hSne
    have hadj : (chainGraph S).Adj (bondU b) (bondV b) := ⟨b, hb, Or.inl ⟨rfl, rfl⟩⟩
    exact ⟨1, le_rfl, bondU b, bondV b, SimpleGraph.Walk.cons hadj .nil,
      SimpleGraph.Walk.IsPath.cons .nil (by simp [hadj.ne]), rfl⟩
  let P_len (k : ℕ) : Prop := ∃ (p q : ℤ × ℤ) (w : (chainGraph S).Walk p q), w.IsPath ∧ w.length = k
  have hbdd : ∀ k, P_len k → k ≤ VS.card := fun k ⟨_, _, w, hw, hwk⟩ => hwk ▸ hpath_len w hw
  have hmax : ∃ k, P_len k ∧ 1 ≤ k ∧ ∀ m, P_len m → m ≤ k := by
    obtain ⟨k0, hk0_1, hk0⟩ := hex1
    let Ks := (Finset.range (VS.card + 1)).filter P_len
    have hKne : Ks.Nonempty := ⟨k0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd k0 hk0)), hk0⟩⟩
    obtain ⟨k, hkmem, hkmax⟩ := Finset.exists_max_image Ks id hKne
    exact ⟨k, (Finset.mem_filter.mp hkmem).2,
      hk0_1.trans (hkmax k0 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd k0 hk0)), hk0⟩)),
      fun m hm => hkmax m (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hbdd m hm)), hm⟩)⟩
  obtain ⟨k, ⟨p, q, w, hw, hwk⟩, _, hmaxk⟩ := hmax
  cases w with
  | nil => simp at hwk; omega
  | @cons _ p₁ _ h₁ w₁ =>
    have hb₁ : edgeBond p p₁ ∈ S := edgeBond_mem h₁
    have hp_inc : bondU (edgeBond p p₁) = p ∨ bondV (edgeBond p p₁) = p := by
      obtain ⟨b, _, hbp⟩ := h₁; rw [edgeBond_eq_of_endpoints hbp]
      rcases hbp with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp
    obtain ⟨b', hb'S, hb'ne, hb'p⟩ := closedChain_exists_other_bond hS hb₁ hp_inc
    let r : ℤ × ℤ := if bondU b' = p then bondV b' else bondU b'
    have hpr : (chainGraph S).Adj p r := by
      dsimp [r]; split_ifs with h
      · exact ⟨b', hb'S, Or.inl ⟨h, rfl⟩⟩
      · exact ⟨b', hb'S, Or.inr ⟨rfl, hb'p.resolve_left h⟩⟩
    have hr_ne_p₁ : r ≠ p₁ := by
      intro heq
      have h1 : edgeBond p r = b' := by
        dsimp [r]; split_ifs with h
        · exact edgeBond_eq_of_endpoints (Or.inl ⟨h, rfl⟩)
        · exact edgeBond_eq_of_endpoints (Or.inr ⟨rfl, hb'p.resolve_left h⟩)
      rw [heq] at h1; exact hb'ne h1.symm
    have hr_in : r ∈ (SimpleGraph.Walk.cons h₁ w₁).support := by
      by_contra hnr
      let w' := SimpleGraph.Walk.cons hpr.symm (SimpleGraph.Walk.cons h₁ w₁)
      have hle := hmaxk w'.length ⟨r, q, w', SimpleGraph.Walk.IsPath.cons hw hnr, rfl⟩
      have hlen' : w'.length = k + 1 := by simp [w', hwk]
      omega
    have hr_in1 : r ∈ w₁.support := by
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hr_in
      exact hr_in.resolve_left hpr.ne.symm
    let seg := (SimpleGraph.Walk.cons h₁ w₁).takeUntil r hr_in
    let cyc : (chainGraph S).Walk r r := SimpleGraph.Walk.cons hpr.symm seg
    have hseg_path : seg.IsPath := hw.takeUntil hr_in
    have hseg_len : 2 ≤ seg.length := by
      have hseg_eq : seg = SimpleGraph.Walk.cons h₁ (w₁.takeUntil r hr_in1) :=
        SimpleGraph.Walk.takeUntil_cons hr_in1 hpr.ne h₁
      rw [hseg_eq, SimpleGraph.Walk.length_cons]
      have hne0 : (w₁.takeUntil r hr_in1).length ≠ 0 := fun h0 =>
        hr_ne_p₁ (SimpleGraph.Walk.eq_of_length_eq_zero h0).symm
      omega
    have hcyc_isCycle : cyc.IsCycle := by
      rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
      exact ⟨by simpa [cyc] using hseg_path, by simp [cyc]; omega⟩
    have hclosed : IsClosedChain (walkBonds cyc) := fun u v => by
      rw [walkBonds_boundary cyc hcyc_isCycle.edges_nodup u v]; split_ifs <;> decide
    exact ⟨r, cyc, hcyc_isCycle, hclosed, ⟨edgeBond r p, by simp [cyc, walkBonds]⟩⟩

private lemma closedChain_exists_odd_cycle :
    ∀ (n : ℕ) (S : Finset Bond), S.card = n → IsClosedChain S → parity S (0, -1) = 1 →
      ∃ (v : ℤ × ℤ) (w : (chainGraph S).Walk v v), w.IsCycle ∧
        IsClosedChain (walkBonds w) ∧ parity (walkBonds w) (0, -1) = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hSn hS hpar
    have hSne : S.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty.mp hempty] at hpar; simp [parity] at hpar
    obtain ⟨v, w, hw_cyc, hw_closed, hw_ne⟩ := closedChain_exists_cycle hS hSne
    by_cases h1 : parity (walkBonds w) (0, -1) = 1
    · exact ⟨v, w, hw_cyc, hw_closed, h1⟩
    · have h0 : parity (walkBonds w) (0, -1) = 0 :=
        ((by decide : ∀ z : ZMod 2, z = 0 ∨ z = 1) (parity (walkBonds w) (0, -1))).resolve_right h1
      let S' := S \ walkBonds w
      have hsub : walkBonds w ⊆ S := walkBonds_subset w
      have hS'_closed : IsClosedChain S' := by
        intro u y
        have hdiff : ∀ b : Bond, bondInd S' b = bondInd S b + bondInd (walkBonds w) b := by
          intro b; by_cases hb1 : b ∈ S <;> by_cases hb2 : b ∈ walkBonds w
          · simp [bondInd, S', hb1, hb2]; decide
          · simp [bondInd, S', hb1, hb2]
          · exact absurd (hsub hb2) hb1
          · simp [bondInd, S', hb1, hb2]
        simp_rw [hdiff]
        have hlin : ∀ A B C D a1 a2 a3 a4 : ZMod 2,
            (A + a1) + (B + a2) + (C + a3) + (D + a4) =
              (A + B + C + D) + (a1 + a2 + a3 + a4) := fun _ _ _ _ _ _ _ _ => by ring
        rw [hlin, hS u y, hw_closed u y, add_zero]
      have hS'_par : parity S' (0, -1) = 1 := by
        have hadd : parity S (0, -1) = parity S' (0, -1) + parity (walkBonds w) (0, -1) := by
          unfold parity
          rw [← Finset.sum_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hsub]
        rw [hadd, h0, add_zero] at hpar; exact hpar
      have hlt : S'.card < n := by
        rw [← hSn, Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
        have hpos : 0 < (walkBonds w).card := Finset.card_pos.mpr hw_ne
        have hle : (walkBonds w).card ≤ S.card := Finset.card_le_card hsub
        omega
      obtain ⟨v', w', hw'_cyc, hw'_cl, hw'_par⟩ := ih S'.card hlt S' rfl hS'_closed hS'_par
      have hleG : chainGraph S' ≤ chainGraph S := fun _ _ ⟨b, hb, h⟩ => ⟨b, Finset.sdiff_subset hb, h⟩
      let wL := w'.mapLe hleG
      have hwL_bonds : walkBonds wL = walkBonds w' := by
        have haux : ∀ {a b : ℤ × ℤ} (u : (chainGraph S').Walk a b),
            walkBonds (u.mapLe hleG) = walkBonds u := by
          intro a b u; induction u with
          | nil => rfl
          | cons _ _ ihu => simp [walkBonds, ihu]
        exact haux w'
      have hwL_cyc : wL.IsCycle :=
        (SimpleGraph.Walk.isCycle_map_iff_of_injective Function.injective_id).mpr hw'_cyc
      exact ⟨v', wL, hwL_cyc, hwL_bonds.symm ▸ hw'_cl, hwL_bonds.symm ▸ hw'_par⟩

private def primalGraph (ω : Config) : SimpleGraph (ℤ × ℤ) where
  Adj p q := ∃ b : Bond, ω b = true ∧ ((bondU b = p ∧ bondV b = q) ∨ (bondU b = q ∧ bondV b = p))
  symm := ⟨fun _ _ ⟨b, hb, h⟩ => h.elim (fun h => ⟨b, hb, Or.inr h⟩) (fun h => ⟨b, hb, Or.inl h⟩)⟩
  loopless := ⟨fun p ⟨b, _, h⟩ => by
    rcases p with ⟨px, py⟩
    rcases b with ⟨(_ | _), u, v⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [bondU, bondV, Prod.mk.injEq] at h1 h2 <;> omega⟩

private def dualGraph (ω : Config) : SimpleGraph (ℤ × ℤ) := primalGraph (dualConfig ω)

private def dualAdjPairs (b : Bond) : (ℤ × ℤ) × (ℤ × ℤ) :=
  match b with
  | (false, (u, v)) => ((u, v - 1), (u, v))
  | (true, (u, v)) => ((u - 1, v), (u, v))

private def dualBoundary (C : Finset (ℤ × ℤ)) : Finset Bond :=
  let candH := C.image (fun p => (false, (p.1, p.2))) ∪ C.image (fun p => (false, (p.1, p.2 + 1)))
  let candV := C.image (fun p => (true, (p.1, p.2))) ∪ C.image (fun p => (true, (p.1 + 1, p.2)))
  (candH ∪ candV).filter (fun b => (dualAdjPairs b).1 ∈ C ↔ (dualAdjPairs b).2 ∉ C)

private lemma mem_dualBoundary_iff (C : Finset (ℤ × ℤ)) (b : Bond) :
    b ∈ dualBoundary C ↔ ((dualAdjPairs b).1 ∈ C ↔ (dualAdjPairs b).2 ∉ C) := by
  unfold dualBoundary
  simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_image, and_iff_right_iff_imp]
  intro h; rcases b with ⟨(_ | _), u, v⟩ <;> simp only [dualAdjPairs] at h
  · by_cases h1 : (u, v) ∈ C
    · left; left; exact ⟨(u, v), h1, rfl⟩
    · left; right; exact ⟨(u, v - 1), h.mpr h1, by simp⟩
  · by_cases h1 : (u, v) ∈ C
    · right; left; exact ⟨(u, v), h1, rfl⟩
    · right; right; exact ⟨(u - 1, v), h.mpr h1, by simp⟩

private lemma dualBoundary_isClosedChain (C : Finset (ℤ × ℤ)) : IsClosedChain (dualBoundary C) := by
  intro u v; simp only [bondInd, mem_dualBoundary_iff, dualAdjPairs]
  by_cases h1 : (u, v) ∈ C <;> by_cases h2 : (u - 1, v) ∈ C <;>
    by_cases h3 : (u, v - 1) ∈ C <;> by_cases h4 : (u - 1, v - 1) ∈ C <;>
    simp [h1, h2, h3, h4] <;> decide

private lemma dualBoundary_parity_one (C : Finset (ℤ × ℤ)) (h0 : (0, -1) ∈ C) :
    parity (dualBoundary C) (0, -1) = 1 := by
  let M : ℤ := (C.sup (fun p : ℤ × ℤ => p.2.natAbs) : ℕ) + 1
  have hM_out : ∀ k : ℤ, M ≤ k → (0, k) ∉ C := by
    intro k hk hm
    have h1 : k.natAbs ≤ C.sup (fun p : ℤ × ℤ => p.2.natAbs) :=
      Finset.le_sup (f := fun p : ℤ × ℤ => p.2.natAbs) hm
    have h2 : k ≤ (k.natAbs : ℤ) := Int.le_natAbs
    have h3 : ((k.natAbs : ℕ) : ℤ) ≤ ((C.sup (fun p : ℤ × ℤ => p.2.natAbs) : ℕ) : ℤ) :=
      Int.ofNat_le.mpr h1
    omega
  have hS_bound : ∀ b ∈ dualBoundary C, b.2.2 ≤ M := by
    intro b hb
    have hmem := (mem_dualBoundary_iff C b).mp hb
    rcases b with ⟨(_ | _), x, y⟩ <;> simp only [dualAdjPairs] at hmem <;> dsimp only
    · by_cases hy : (x, y) ∈ C
      · have h1 := Finset.le_sup (f := fun p : ℤ × ℤ => p.2.natAbs) hy
        have h2 : y ≤ (y.natAbs : ℤ) := Int.le_natAbs
        have h3 : ((y.natAbs : ℕ) : ℤ) ≤ ((C.sup (fun p : ℤ × ℤ => p.2.natAbs) : ℕ) : ℤ) := Int.ofNat_le.mpr h1
        omega
      · have h1 := Finset.le_sup (f := fun p : ℤ × ℤ => p.2.natAbs) (hmem.mpr hy)
        have h2 : y - 1 ≤ ((y - 1).natAbs : ℤ) := Int.le_natAbs
        have h3 : (((y - 1).natAbs : ℕ) : ℤ) ≤ ((C.sup (fun p : ℤ × ℤ => p.2.natAbs) : ℕ) : ℤ) := Int.ofNat_le.mpr h1
        omega
    · by_cases hy : (x, y) ∈ C
      · have h1 := Finset.le_sup (f := fun p : ℤ × ℤ => p.2.natAbs) hy
        have h2 : y ≤ (y.natAbs : ℤ) := Int.le_natAbs
        have h3 : ((y.natAbs : ℕ) : ℤ) ≤ ((C.sup (fun p : ℤ × ℤ => p.2.natAbs) : ℕ) : ℤ) := Int.ofNat_le.mpr h1
        omega
      · have h1 := Finset.le_sup (f := fun p : ℤ × ℤ => p.2.natAbs) (hmem.mpr hy)
        have h2 : y ≤ (y.natAbs : ℤ) := Int.le_natAbs
        have h3 : ((y.natAbs : ℕ) : ℤ) ≤ ((C.sup (fun p : ℤ × ℤ => p.2.natAbs) : ℕ) : ℤ) := Int.ofNat_le.mpr h1
        omega
  let indC (k : ℤ) : ZMod 2 := if (0, k) ∈ C then 1 else 0
  have hstep : ∀ k : ℤ, bondInd (dualBoundary C) (false, (0, k)) = indC (k - 1) + indC k := by
    intro k; simp only [bondInd, mem_dualBoundary_iff, dualAdjPairs, indC]
    by_cases h1 : (0, k - 1) ∈ C <;> by_cases h2 : (0, k) ∈ C <;> simp [h1, h2]
    decide
  have hsum_eq : parity (dualBoundary C) (0, -1) =
      ∑ k ∈ Finset.Ioc (-1 : ℤ) M, (indC (k - 1) + indC k) := by
    unfold parity; rw [← Finset.sum_filter]
    have h1 : ∑ k ∈ Finset.Ioc (-1 : ℤ) M, (indC (k - 1) + indC k) =
        ∑ k ∈ (Finset.Ioc (-1 : ℤ) M).filter (fun k => (false, (0, k)) ∈ dualBoundary C), (1 : ZMod 2) := by
      simp_rw [← hstep, bondInd, Finset.sum_filter]
    rw [h1]
    refine Finset.sum_bij (fun b _ => b.2.2) ?_ ?_ ?_ ?_
    · intro b hb; simp only [Finset.mem_filter] at hb ⊢
      rcases b with ⟨t, x, y⟩; rcases hb with ⟨hbS, rfl, rfl, hy⟩
      exact ⟨Finset.mem_Ioc.mpr ⟨hy, hS_bound _ hbS⟩, hbS⟩
    · intro b₁ hb₁ b₂ hb₂ h; simp only [Finset.mem_filter] at hb₁ hb₂
      rcases b₁ with ⟨t₁, x₁, y₁⟩; rcases b₂ with ⟨t₂, x₂, y₂⟩; dsimp only at h
      rcases hb₁ with ⟨_, rfl, rfl, _⟩; rcases hb₂ with ⟨_, rfl, rfl, _⟩; subst h; rfl
    · intro k hk; simp only [Finset.mem_filter, Finset.mem_Ioc] at hk
      exact ⟨(false, (0, k)), by simp [hk.1.1, hk.2], rfl⟩
    · intro _ _; rfl
  rw [hsum_eq]
  have htele : ∀ n : ℕ, ∑ k ∈ Finset.Ioc (-1 : ℤ) (-1 + (n : ℤ)), (indC (k - 1) + indC k) =
      indC (-1) + indC (-1 + (n : ℤ)) := by
    intro n; induction n with
    | zero =>
      simp only [Nat.cast_zero, add_zero, Finset.Ioc_self, Finset.sum_empty]
      exact (parity_add_eq_zero _).symm
    | succ n ih =>
      have hI : Finset.Ioc (-1 : ℤ) (-1 + ((n + 1 : ℕ) : ℤ)) =
          insert (-1 + ((n + 1 : ℕ) : ℤ)) (Finset.Ioc (-1 : ℤ) (-1 + (n : ℤ))) := by
        ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hI, Finset.sum_insert (by simp), ih]
      have hsub : (-1 : ℤ) + ((n + 1 : ℕ) : ℤ) - 1 = (-1 : ℤ) + (n : ℤ) := by omega
      rw [hsub]
      exact (by decide : ∀ a b c : ZMod 2, (b + c) + (a + b) = a + c) _ _ _
  obtain ⟨n, hn⟩ : ∃ n : ℕ, M = -1 + (n : ℤ) := ⟨(M + 1).toNat, by omega⟩
  rw [hn, htele]
  have h1 : indC (-1) = 1 := by simp [indC, h0]
  have h2 : indC (-1 + (n : ℤ)) = 0 := by rw [← hn]; simp [indC, hM_out M le_rfl]
  rw [h1, h2, add_zero]

private lemma dualBoundary_open {ω : Config} {C : Finset (ℤ × ℤ)}
    (hclosed : ∀ p ∈ C, ∀ q, (dualGraph ω).Adj p q → q ∈ C) :
    ∀ b ∈ dualBoundary C, ω b = true := by
  intro b hb
  have hsep := (mem_dualBoundary_iff C b).mp hb
  by_contra hfalse
  have hbf : ω b = false := by cases h : ω b <;> simp_all
  have hadj : (dualGraph ω).Adj (dualAdjPairs b).1 (dualAdjPairs b).2 := by
    rcases b with ⟨(_ | _), u, v⟩
    · refine ⟨(true, (u, v - 1)), ?_, Or.inl ⟨rfl, by simp [bondV, dualAdjPairs]⟩⟩
      simp [dualConfig, dualBond, hbf]
    · refine ⟨(false, (u - 1, v)), ?_, Or.inl ⟨rfl, by simp [bondV, dualAdjPairs]⟩⟩
      simp [dualConfig, dualBond, hbf]
  by_cases h1 : (dualAdjPairs b).1 ∈ C
  · exact hsep.mp h1 (hclosed _ h1 _ hadj)
  · have h2 : (dualAdjPairs b).2 ∈ C := by by_contra h2n; exact h1 (hsep.mpr h2n)
    exact h1 (hclosed _ h2 _ hadj.symm)

private def phiHom (ω : ℤ × ℤ → Bool) : primalGraph (toConfig ω) →g coinGraph ω where
  toFun := phi
  map_rel' := by
    rintro p q ⟨b, hb, hbp⟩
    have hne : phi p ≠ phi q := fun h => by
      have hpq := phi_injective h
      rcases b with ⟨(_ | _), u, v⟩ <;> rcases hbp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [bondU, bondV] at hpq
    refine ⟨?_, hne⟩
    rcases b with ⟨(_ | _), u, v⟩
    · have hω : ω (u + v, u - v) = true := by simpa [toConfig, bondToSq] using hb
      left; refine ⟨u + v, u - v, hω, ?_⟩
      rcases hbp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [bondU, bondV, phi]; refine congrArg₂ (fun a b => s(a, b)) ?_ ?_ <;> (ext <;> dsimp only <;> omega)
      · rw [Sym2.eq_swap]; simp only [bondU, bondV, phi]; refine congrArg₂ (fun a b => s(a, b)) ?_ ?_ <;> (ext <;> dsimp only <;> omega)
    · have hω : ω (u + v, u - v - 1) = false := by
        simp only [toConfig, bondToSq, ↓reduceIte, Bool.not_eq_true'] at hb; exact hb
      right; refine ⟨u + v, u - v - 1, hω, ?_⟩
      rcases hbp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp only [bondU, bondV, phi]; refine congrArg₂ (fun a b => s(a, b)) ?_ ?_ <;> (ext <;> dsimp only <;> omega)
      · rw [Sym2.eq_swap]; simp only [bondU, bondV, phi]; refine congrArg₂ (fun a b => s(a, b)) ?_ ?_ <;> (ext <;> dsimp only <;> omega)

private noncomputable def planeHomeo : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := ((p.1 + p.2) / 2, (p.1 - p.2) / 2)
  invFun q := (q.1 + q.2, q.1 - q.2)
  left_inv := fun ⟨x, y⟩ => by ext <;> dsimp only <;> ring
  right_inv := fun ⟨a, b⟩ => by ext <;> dsimp only <;> ring
  continuous_toFun := ((continuous_fst.add continuous_snd).div_const 2).prodMk
    ((continuous_fst.sub continuous_snd).div_const 2)
  continuous_invFun := (continuous_fst.add continuous_snd).prodMk
    (continuous_fst.sub continuous_snd)

private lemma planeHomeo_target : planeHomeo target = ((1 / 4 : ℝ), (-1 / 4 : ℝ)) := by
  ext <;> simp [planeHomeo, target] <;> norm_num

private lemma planeHomeo_image_segment_bond (b : Bond) :
    planeHomeo '' segment ℝ (toPlane (phi (bondU b))) (toPlane (phi (bondV b))) = bondSeg b := by
  ext ⟨a, b'⟩
  simp only [mem_image, segment_eq_image, mem_Icc]
  constructor
  · rintro ⟨p, ⟨t, ⟨ht0, ht1⟩, rfl⟩, hp⟩
    have h1 := congrArg Prod.fst hp; have h2 := congrArg Prod.snd hp
    rcases b with ⟨(_ | _), u, v⟩ <;>
      simp only [planeHomeo, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, toPlane, phi,
        bondU, bondV, bondSeg, mem_ofPred_eq, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk,
        Int.cast_add, Int.cast_sub, Int.cast_one] at h1 h2 ⊢
    · exact ⟨by linarith, by linarith, by linarith⟩
    · exact ⟨by linarith, by linarith, by linarith⟩
  · intro hq
    rcases b with ⟨(_ | _), u, v⟩ <;> simp only [bondSeg, mem_ofPred_eq] at hq
    · refine ⟨planeHomeo.symm (a, b'), ⟨a - (u : ℝ), ⟨by linarith, by linarith⟩, ?_⟩, planeHomeo.apply_symm_apply _⟩
      ext <;> simp only [planeHomeo, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk,
        toPlane, phi, bondU, bondV, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk,
        Int.cast_add, Int.cast_sub, Int.cast_one] <;> linarith
    · refine ⟨planeHomeo.symm (a, b'), ⟨b' - (v : ℝ), ⟨by linarith, by linarith⟩, ?_⟩, planeHomeo.apply_symm_apply _⟩
      ext <;> simp only [planeHomeo, Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk,
        toPlane, phi, bondU, bondV, smul_eq_mul, Prod.smul_mk, Prod.mk_add_mk,
        Int.cast_add, Int.cast_sub, Int.cast_one] <;> linarith

private lemma isBounded_image_planeHomeo_symm {U : Set (ℝ × ℝ)} (hU : Bornology.IsBounded U) :
    Bornology.IsBounded (planeHomeo.symm '' U) := by
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mp hU
  refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mpr ⟨2 * max R 0, ?_⟩
  rintro _ ⟨⟨a, b⟩, hab, rfl⟩
  have h1 := hR hab
  rw [Metric.mem_closedBall, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at h1 ⊢
  simp only [Prod.fst_zero, Prod.snd_zero, sub_zero, planeHomeo,
    Homeomorph.homeomorph_mk_coe_symm, Equiv.coe_fn_symm_mk] at h1 ⊢
  have ha : |a| ≤ max R 0 := (le_max_left _ _).trans (h1.trans (le_max_left R 0))
  have hb : |b| ≤ max R 0 := (le_max_right _ _).trans (h1.trans (le_max_left R 0))
  exact max_le ((abs_add_le a b).trans (by linarith)) ((abs_sub a b).trans (by linarith))

/-! ### Section 4: Boxes, Cylinder Measurability, Infinite Connectivity & Dual-Walk Crossing Sum -/

private def gridGraph : SimpleGraph (ℤ × ℤ) where
  Adj p q := ∃ b : Bond, (bondU b = p ∧ bondV b = q) ∨ (bondU b = q ∧ bondV b = p)
  symm := ⟨fun _ _ ⟨b, h⟩ => h.elim (fun h => ⟨b, Or.inr h⟩) (fun h => ⟨b, Or.inl h⟩)⟩
  loopless := ⟨fun p ⟨b, h⟩ => by
    rcases p with ⟨px, py⟩
    rcases b with ⟨(_ | _), u, v⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [bondU, bondV, Prod.mk.injEq] at h1 h2 <;> omega⟩

private def walkCrossings (S : Finset Bond) : ∀ {p q : ℤ × ℤ}, gridGraph.Walk p q → ZMod 2
  | _, _, .nil => 0
  | p, _, @SimpleGraph.Walk.cons _ _ _ r _ _ w =>
      bondInd S (dualBond (edgeBond p r)) + walkCrossings S w

private lemma parity_add_of_gridAdj {S : Finset Bond} (hS : IsClosedChain S)
    {p q : ℤ × ℤ} (h : gridGraph.Adj p q) :
    parity S p + parity S q = bondInd S (dualBond (edgeBond p q)) := by
  obtain ⟨⟨(_ | _), u, v⟩, hbp⟩ := h
  · rcases hbp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [edgeBond_eq_of_endpoints (Or.inl ⟨rfl, rfl⟩)]
      simpa [bondU, bondV, dualBond] using parity_step_x S hS u v
    · rw [edgeBond_eq_of_endpoints (Or.inr ⟨rfl, rfl⟩), add_comm]
      simpa [bondU, bondV, dualBond] using parity_step_x S hS u v
  · rcases hbp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [edgeBond_eq_of_endpoints (Or.inl ⟨rfl, rfl⟩)]
      simpa [bondU, bondV, dualBond] using parity_step_y S u v
    · rw [edgeBond_eq_of_endpoints (Or.inr ⟨rfl, rfl⟩), add_comm]
      simpa [bondU, bondV, dualBond] using parity_step_y S u v

private lemma walkCrossings_eq_parity_add {S : Finset Bond} (hS : IsClosedChain S)
    {p q : ℤ × ℤ} (w : gridGraph.Walk p q) :
    walkCrossings S w = parity S p + parity S q := by
  induction w with
  | nil => simp [walkCrossings, parity_add_eq_zero]
  | @cons a b c hadj w' ih =>
    simp only [walkCrossings, ih, ← parity_add_of_gridAdj hS hadj]
    exact (by decide : ∀ x y z : ZMod 2, (x + y) + (y + z) = x + z) _ _ _

private lemma walkCrossings_append {S : Finset Bond} {p q r : ℤ × ℤ}
    (w₁ : gridGraph.Walk p q) (w₂ : gridGraph.Walk q r) :
    walkCrossings S (w₁.append w₂) = walkCrossings S w₁ + walkCrossings S w₂ := by
  induction w₁ with
  | nil => simp [walkCrossings]
  | cons _ _ ih => simp [walkCrossings, ih, add_assoc]

private lemma walkCrossings_copy {S : Finset Bond} {p q p' q' : ℤ × ℤ}
    (w : gridGraph.Walk p q) (hp : p = p') (hq : q = q') :
    walkCrossings S (w.copy hp hq) = walkCrossings S w := by
  subst hp; subst hq; rfl

private lemma walkCrossings_eq_zero_of_forall {S : Finset Bond} {p q : ℤ × ℤ}
    (w : gridGraph.Walk p q) (h : ∀ d ∈ w.darts, dualBond (edgeBond d.fst d.snd) ∉ S) :
    walkCrossings S w = 0 := by
  induction w with
  | nil => rfl
  | @cons a b c hadj w' ih =>
    have h1 : dualBond (edgeBond a b) ∉ S := h ⟨(a, b), hadj⟩ (by simp)
    have h2 : walkCrossings S w' = 0 := ih fun d hd => h d (by simp [hd])
    simp [walkCrossings, bondInd, h1, h2]

private noncomputable def box (R : ℤ) : Finset (ℤ × ℤ) := Finset.Icc (-R) R ×ˢ Finset.Icc (-R) R

private lemma mem_box_iff (R : ℤ) (p : ℤ × ℤ) :
    p ∈ box R ↔ -R ≤ p.1 ∧ p.1 ≤ R ∧ -R ≤ p.2 ∧ p.2 ≤ R := by
  simp [box, and_assoc]

private noncomputable def boxBdy (R : ℤ) : Finset (ℤ × ℤ) :=
  (box R).filter (fun p => |p.1| = R ∨ |p.2| = R)

private noncomputable def boxBonds (R : ℤ) : Finset Bond :=
  ((Finset.Icc (-R) (R - 1) ×ˢ Finset.Icc (-R) R).image (fun p => (false, p))) ∪
  ((Finset.Icc (-R) R ×ˢ Finset.Icc (-R) (R - 1)).image (fun p => (true, p)))

private lemma mem_boxBonds_iff (R : ℤ) (b : Bond) :
    b ∈ boxBonds R ↔ bondU b ∈ box R ∧ bondV b ∈ box R := by
  rcases b with ⟨(_ | _), u, v⟩ <;> simp only [boxBonds, Finset.mem_union, Finset.mem_image,
    Finset.mem_product, Finset.mem_Icc, bondU, bondV, mem_box_iff, Prod.mk.injEq,
    reduceCtorEq, false_and, true_and]
  · constructor
    · rintro (⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl, rfl⟩ | ⟨_, _, h⟩)
      · omega
      · exact h.elim
    · intro h; left; exact ⟨(u, v), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl⟩
  · constructor
    · rintro (⟨_, _, h⟩ | ⟨⟨x, y⟩, ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩, rfl, rfl⟩)
      · exact h.elim
      · omega
    · intro h; right; exact ⟨(u, v), ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩, rfl⟩

private def graphWithout (ω : Config) (F : Finset Bond) : SimpleGraph (ℤ × ℤ) where
  Adj p q := ∃ b : Bond, b ∉ F ∧ ω b = true ∧
    ((bondU b = p ∧ bondV b = q) ∨ (bondU b = q ∧ bondV b = p))
  symm := ⟨fun _ _ ⟨b, hF, hb, h⟩ => h.elim (fun h => ⟨b, hF, hb, Or.inr h⟩) (fun h => ⟨b, hF, hb, Or.inl h⟩)⟩
  loopless := ⟨fun p ⟨b, _, _, h⟩ => by
    rcases p with ⟨px, py⟩
    rcases b with ⟨(_ | _), u, v⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [bondU, bondV, Prod.mk.injEq] at h1 h2 <;> omega⟩

private lemma graphWithout_empty (ω : Config) : graphWithout ω ∅ = primalGraph ω := by
  ext p q; simp [graphWithout, primalGraph]

private lemma graphWithout_le_primal (ω : Config) (F : Finset Bond) :
    graphWithout ω F ≤ primalGraph ω := fun _ _ ⟨b, _, hb, h⟩ => ⟨b, hb, h⟩

private lemma primalGraph_le_grid (ω : Config) : primalGraph ω ≤ gridGraph :=
  fun _ _ ⟨b, _, h⟩ => ⟨b, h⟩

private def boxGraphWithout (ω : Config) (F : Finset Bond) (R : ℤ) : SimpleGraph (ℤ × ℤ) where
  Adj p q := ∃ b ∈ boxBonds R, b ∉ F ∧ ω b = true ∧
    ((bondU b = p ∧ bondV b = q) ∨ (bondU b = q ∧ bondV b = p))
  symm := ⟨fun _ _ ⟨b, hR, hF, hb, h⟩ =>
    h.elim (fun h => ⟨b, hR, hF, hb, Or.inr h⟩) (fun h => ⟨b, hR, hF, hb, Or.inl h⟩)⟩
  loopless := ⟨fun p ⟨b, _, _, _, h⟩ => by
    rcases p with ⟨px, py⟩
    rcases b with ⟨(_ | _), u, v⟩ <;> rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      simp only [bondU, bondV, Prod.mk.injEq] at h1 h2 <;> omega⟩

private lemma boxGraphWithout_le (ω : Config) (F : Finset Bond) (R : ℤ) :
    boxGraphWithout ω F R ≤ graphWithout ω F :=
  fun _ _ ⟨b, _, hF, hb, h⟩ => ⟨b, hF, hb, h⟩

private lemma isCylinder_of_depends_on {F : Finset Bond} {Q : Config → Prop}
    (hdep : ∀ ω₁ ω₂, (∀ b ∈ F, ω₁ b = ω₂ b) → (Q ω₁ ↔ Q ω₂)) :
    ∃ T : Set (↥F → Bool), {ω | Q ω} = cylinder (α := fun _ : Bond => Bool) F T := by
  let T : Set (↥F → Bool) := {x | Q (fun b => if h : b ∈ F then x ⟨b, h⟩ else false)}
  refine ⟨T, ?_⟩
  ext ω
  simp only [mem_ofPred_eq]
  change Q ω ↔ Q (fun b => if h : b ∈ F then ω b else false)
  exact hdep ω _ fun b hb => by simp [hb]

private lemma measurableSet_of_depends_on {F : Finset Bond} {Q : Config → Prop}
    (hdep : ∀ ω₁ ω₂, (∀ b ∈ F, ω₁ b = ω₂ b) → (Q ω₁ ↔ Q ω₂)) :
    MeasurableSet {ω | Q ω} := by
  obtain ⟨T, hT⟩ := isCylinder_of_depends_on hdep
  rw [hT]; exact measurableSet_cylinder_bool F T

private lemma graphWithout_reachable_iff_exists_box (ω : Config) (F : Finset Bond) (u v : ℤ × ℤ) :
    (graphWithout ω F).Reachable u v ↔ ∃ n : ℕ, (boxGraphWithout ω F n).Reachable u v := by
  constructor
  · rintro ⟨w⟩
    let n : ℕ := w.support.toFinset.sup (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs)
    refine ⟨n, ⟨?_⟩⟩
    have hsub : ∀ {a b : ℤ × ℤ} (t : (graphWithout ω F).Walk a b),
        (∀ x ∈ t.support, x ∈ box n) → (boxGraphWithout ω F n).Walk a b := by
      intro a b t
      induction t with
      | nil => intro _; exact .nil
      | @cons a c b hadj t' ih =>
        intro hmem
        have ha : a ∈ box n := hmem a (by simp)
        have hc : c ∈ box n := hmem c (by simp)
        have hadj' : (boxGraphWithout ω F n).Adj a c := by
          obtain ⟨e, hF, he, hbp⟩ := hadj
          refine ⟨e, (mem_boxBonds_iff n e).mpr ?_, hF, he, hbp⟩
          rcases hbp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨ha, hc⟩
          · exact ⟨hc, ha⟩
        exact SimpleGraph.Walk.cons hadj' (ih fun x hx => hmem x (by simp [hx]))
    exact hsub w fun x hx => by
      have h1 : max x.1.natAbs x.2.natAbs ≤ n :=
        Finset.le_sup (f := fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs) (List.mem_toFinset.mpr hx)
      have hx1 : |x.1| = (x.1.natAbs : ℤ) := Int.abs_eq_natAbs _
      have hy1 : |x.2| = (x.2.natAbs : ℤ) := Int.abs_eq_natAbs _
      rw [mem_box_iff]; omega
  · rintro ⟨n, h⟩; exact h.mono (boxGraphWithout_le ω F n)

private lemma measurableSet_reachable_without (F : Finset Bond) (u v : ℤ × ℤ) :
    MeasurableSet {ω : Config | (graphWithout ω F).Reachable u v} := by
  have heq : {ω : Config | (graphWithout ω F).Reachable u v} =
      ⋃ n : ℕ, {ω : Config | (boxGraphWithout ω F n).Reachable u v} := by
    ext ω; simp [graphWithout_reachable_iff_exists_box]
  rw [heq]
  refine MeasurableSet.iUnion fun n => measurableSet_of_depends_on (F := boxBonds n) fun ω₁ ω₂ h => ?_
  have hg : boxGraphWithout ω₁ F n = boxGraphWithout ω₂ F n := by
    ext p q; simp only [boxGraphWithout]
    exact exists_congr fun b => and_congr_right fun hb => by rw [h b hb]
  rw [hg]

private lemma measurableSet_reachable (u v : ℤ × ℤ) :
    MeasurableSet {ω : Config | (primalGraph ω).Reachable u v} := by
  simpa [graphWithout_empty] using measurableSet_reachable_without ∅ u v

private def InfConnWithout (ω : Config) (F : Finset Bond) (v : ℤ × ℤ) : Prop :=
  ∀ n : ℕ, ∃ w : ℤ × ℤ, ((n : ℤ) ≤ |w.1| ∨ (n : ℤ) ≤ |w.2|) ∧ (graphWithout ω F).Reachable v w

private def InfConn (ω : Config) (v : ℤ × ℤ) : Prop := InfConnWithout ω ∅ v

private lemma infConn_iff (ω : Config) (v : ℤ × ℤ) :
    InfConn ω v ↔ ∀ n : ℕ, ∃ w : ℤ × ℤ, ((n : ℤ) ≤ |w.1| ∨ (n : ℤ) ≤ |w.2|) ∧ (primalGraph ω).Reachable v w := by
  simp [InfConn, InfConnWithout, graphWithout_empty]

private lemma measurableSet_infConnWithout (F : Finset Bond) (v : ℤ × ℤ) :
    MeasurableSet {ω : Config | InfConnWithout ω F v} := by
  have heq : {ω : Config | InfConnWithout ω F v} =
      ⋂ n : ℕ, ⋃ w : ℤ × ℤ, ⋃ (_ : (n : ℤ) ≤ |w.1| ∨ (n : ℤ) ≤ |w.2|),
        {ω : Config | (graphWithout ω F).Reachable v w} := by
    ext ω; simp [InfConnWithout]
  rw [heq]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun w =>
    MeasurableSet.iUnion fun _ => measurableSet_reachable_without F v w

private lemma measurableSet_infConn (v : ℤ × ℤ) : MeasurableSet {ω : Config | InfConn ω v} :=
  measurableSet_infConnWithout ∅ v

private def ReachOut (ω : Config) (F : Finset Bond) (v : ℤ × ℤ) (n : ℕ) : Prop :=
  ∃ w ∈ boxBdy n, (boxGraphWithout ω F n).Reachable v w

private lemma walk_first_exit {ω : Config} {F : Finset Bond} {n : ℕ} {a b : ℤ × ℤ}
    (w : (graphWithout ω F).Walk a b) (ha : |a.1| < n ∧ |a.2| < n)
    (hb : (n : ℤ) ≤ |b.1| ∨ (n : ℤ) ≤ |b.2|) :
    ReachOut ω F a n := by
  induction w with
  | nil => omega
  | @cons a c b hadj w' ih =>
    have ha1 := abs_lt.mp ha.1
    have ha2 := abs_lt.mp ha.2
    have hstep : (c.1 = a.1 + 1 ∧ c.2 = a.2) ∨ (c.1 = a.1 - 1 ∧ c.2 = a.2) ∨
        (c.1 = a.1 ∧ c.2 = a.2 + 1) ∨ (c.1 = a.1 ∧ c.2 = a.2 - 1) := by
      obtain ⟨⟨(_ | _), x, y⟩, _, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hadj <;> simp [bondU, bondV]
    have ha_box : a ∈ box n := (mem_box_iff n a).mpr (by omega)
    have hc_box : c ∈ box n := (mem_box_iff n c).mpr (by rcases hstep with h | h | h | h <;> omega)
    have hadj_box : (boxGraphWithout ω F n).Adj a c := by
      obtain ⟨e, hF, he, hbp⟩ := hadj
      refine ⟨e, (mem_boxBonds_iff n e).mpr ?_, hF, he, hbp⟩
      rcases hbp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨ha_box, hc_box⟩
      · exact ⟨hc_box, ha_box⟩
    by_cases hc : |c.1| < n ∧ |c.2| < n
    · obtain ⟨z, hz, hcz⟩ := ih hc hb
      exact ⟨z, hz, (SimpleGraph.Walk.cons hadj_box .nil).reachable.trans hcz⟩
    · refine ⟨c, Finset.mem_filter.mpr ⟨hc_box, ?_⟩, (SimpleGraph.Walk.cons hadj_box .nil).reachable⟩
      have hcb := (mem_box_iff n c).mp hc_box
      have hc1 : |c.1| ≤ n := abs_le.mpr ⟨hcb.1, hcb.2.1⟩
      have hc2 : |c.2| ≤ n := abs_le.mpr ⟨hcb.2.2.1, hcb.2.2.2⟩
      by_cases h1 : |c.1| < n
      · right; have h2 : ¬ |c.2| < n := fun h => hc ⟨h1, h⟩; omega
      · left; omega

private lemma reachOut_anti {ω : Config} {F : Finset Bond} {v : ℤ × ℤ} {m n : ℕ}
    (hv : |v.1| < m ∧ |v.2| < m) (hmn : m ≤ n) (h : ReachOut ω F v n) :
    ReachOut ω F v m := by
  obtain ⟨w, hw, hreach⟩ := h
  obtain ⟨p⟩ := hreach.mono (boxGraphWithout_le ω F n)
  have hwb : (m : ℤ) ≤ |w.1| ∨ (m : ℤ) ≤ |w.2| := by
    have := (Finset.mem_filter.mp hw).2; omega
  exact walk_first_exit p hv hwb

private lemma infConnWithout_iff_forall_reachOut {ω : Config} {F : Finset Bond} {v : ℤ × ℤ}
    {N₀ : ℕ} (hN₀ : |v.1| < N₀ ∧ |v.2| < N₀) :
    InfConnWithout ω F v ↔ ∀ n : ℕ, ReachOut ω F v (n + N₀) := by
  constructor
  · intro h n
    obtain ⟨w, hw, ⟨p⟩⟩ := h (n + N₀)
    exact walk_first_exit p (by omega) (by push_cast at hw ⊢; exact hw)
  · intro h n
    obtain ⟨w, hw, hr⟩ := h n
    refine ⟨w, ?_, hr.mono (boxGraphWithout_le ω F (n + N₀))⟩
    have := (Finset.mem_filter.mp hw).2; omega

private def HasAtLeastKInfClusters (k : ℕ) (ω : Config) : Prop :=
  ∃ f : Fin k → ℤ × ℤ, (∀ i, InfConn ω (f i)) ∧
    ∀ i j, i ≠ j → ¬ (primalGraph ω).Reachable (f i) (f j)

private lemma measurableSet_hasAtLeastKInfClusters (k : ℕ) :
    MeasurableSet {ω : Config | HasAtLeastKInfClusters k ω} := by
  have heq : {ω : Config | HasAtLeastKInfClusters k ω} =
      ⋃ f : Fin k → ℤ × ℤ,
        (⋂ i : Fin k, {ω | InfConn ω (f i)}) ∩
        (⋂ i : Fin k, ⋂ j : Fin k, ⋂ (_ : i ≠ j), {ω | (primalGraph ω).Reachable (f i) (f j)}ᶜ) := by
    ext ω; simp [HasAtLeastKInfClusters]
  rw [heq]
  exact MeasurableSet.iUnion fun f =>
    (MeasurableSet.iInter fun i => measurableSet_infConn (f i)).inter
      (MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        MeasurableSet.iInter fun _ => (measurableSet_reachable (f i) (f j)).compl)

private def InfConnAvoid (ω : Config) (v a : ℤ × ℤ) : Prop :=
  ∀ n : ℕ, ∃ z : ℤ × ℤ, ((n : ℤ) ≤ |z.1| ∨ (n : ℤ) ≤ |z.2|) ∧ ReachAvoid (primalGraph ω) v a z

private def IsGlobalTrif (ω : Config) (v : ℤ × ℤ) : Prop :=
  ∃ a b c : ℤ × ℤ,
    (primalGraph ω).Reachable v a ∧ (primalGraph ω).Reachable v b ∧ (primalGraph ω).Reachable v c ∧
    InfConnAvoid ω v a ∧ InfConnAvoid ω v b ∧ InfConnAvoid ω v c ∧
    a ≠ v ∧ b ≠ v ∧ c ≠ v ∧
    ¬ ReachAvoid (primalGraph ω) v a b ∧
    ¬ ReachAvoid (primalGraph ω) v a c ∧
    ¬ ReachAvoid (primalGraph ω) v b c

private lemma measurableSet_reachAvoid (v x y : ℤ × ℤ) :
    MeasurableSet {ω : Config | ReachAvoid (primalGraph ω) v x y} := by
  have heq : {ω : Config | ReachAvoid (primalGraph ω) v x y} =
      ⋃ (_ : x ≠ v), ⋃ (_ : y ≠ v), ⋃ n : ℕ,
        {ω : Config | ∃ p : (boxGraphWithout ω ∅ n).Walk x y, v ∉ p.support} := by
    ext ω; simp only [mem_ofPred_eq, ReachAvoid, mem_iUnion]
    constructor
    · rintro ⟨hx, hy, p, hp⟩
      let n : ℕ := p.support.toFinset.sup (fun q : ℤ × ℤ => max q.1.natAbs q.2.natAbs)
      refine ⟨hx, hy, n, ?_⟩
      have hsub : ∀ {a b : ℤ × ℤ} (t : (primalGraph ω).Walk a b),
          (∀ z ∈ t.support, z ∈ box n) → v ∉ t.support →
          ∃ t' : (boxGraphWithout ω ∅ n).Walk a b, v ∉ t'.support := by
        intro a b t
        induction t with
        | nil => intro _ hnv; exact ⟨.nil, hnv⟩
        | @cons a c b hadj t' ih =>
          intro hmem hnv
          have ha : a ∈ box n := hmem a (by simp)
          have hc : c ∈ box n := hmem c (by simp)
          have hadj' : (boxGraphWithout ω ∅ n).Adj a c := by
            obtain ⟨e, he, hbp⟩ := hadj
            refine ⟨e, (mem_boxBonds_iff n e).mpr ?_, by simp, he, hbp⟩
            rcases hbp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨ha, hc⟩
            · exact ⟨hc, ha⟩
          obtain ⟨w', hw'⟩ := ih (fun z hz => hmem z (by simp [hz])) (fun hv => hnv (by simp [hv]))
          refine ⟨SimpleGraph.Walk.cons hadj' w', fun hv => ?_⟩
          simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv hnv
          rcases hv with rfl | hv'
          · exact hnv (Or.inl rfl)
          · exact hw' hv'
      exact hsub p (fun z hz => by
        have h1 : max z.1.natAbs z.2.natAbs ≤ n :=
          Finset.le_sup (f := fun q : ℤ × ℤ => max q.1.natAbs q.2.natAbs) (List.mem_toFinset.mpr hz)
        have hx1 : |z.1| = (z.1.natAbs : ℤ) := Int.abs_eq_natAbs _
        have hy1 : |z.2| = (z.2.natAbs : ℤ) := Int.abs_eq_natAbs _
        rw [mem_box_iff]; omega) hp
    · rintro ⟨hx, hy, n, p, hp⟩
      have hle : boxGraphWithout ω ∅ n ≤ primalGraph ω :=
        (boxGraphWithout_le ω ∅ n).trans (graphWithout_le_primal ω ∅)
      refine ⟨hx, hy, p.mapLe hle, ?_⟩
      simpa [SimpleGraph.Walk.support_map] using hp
  rw [heq]
  refine MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun _ => MeasurableSet.iUnion fun n => ?_
  refine measurableSet_of_depends_on (F := boxBonds n) fun ω₁ ω₂ h => ?_
  have hg : boxGraphWithout ω₁ ∅ n = boxGraphWithout ω₂ ∅ n := by
    ext p q; simp only [boxGraphWithout]
    exact exists_congr fun b => and_congr_right fun hb => by rw [h b hb]
  rw [hg]

private lemma measurableSet_infConnAvoid (v a : ℤ × ℤ) :
    MeasurableSet {ω : Config | InfConnAvoid ω v a} := by
  have heq : {ω : Config | InfConnAvoid ω v a} =
      ⋂ n : ℕ, ⋃ z : ℤ × ℤ, ⋃ (_ : (n : ℤ) ≤ |z.1| ∨ (n : ℤ) ≤ |z.2|),
        {ω : Config | ReachAvoid (primalGraph ω) v a z} := by
    ext ω; simp [InfConnAvoid]
  rw [heq]
  exact MeasurableSet.iInter fun n => MeasurableSet.iUnion fun z =>
    MeasurableSet.iUnion fun _ => measurableSet_reachAvoid v a z

private lemma measurableSet_isGlobalTrif (v : ℤ × ℤ) :
    MeasurableSet {ω : Config | IsGlobalTrif ω v} := by
  have heq : {ω : Config | IsGlobalTrif ω v} =
      ⋃ a : ℤ × ℤ, ⋃ b : ℤ × ℤ, ⋃ c : ℤ × ℤ,
        ⋃ (_ : a ≠ v ∧ b ≠ v ∧ c ≠ v),
          {ω | (primalGraph ω).Reachable v a} ∩
          {ω | (primalGraph ω).Reachable v b} ∩
          {ω | (primalGraph ω).Reachable v c} ∩
          {ω | InfConnAvoid ω v a} ∩ {ω | InfConnAvoid ω v b} ∩ {ω | InfConnAvoid ω v c} ∩
          {ω | ReachAvoid (primalGraph ω) v a b}ᶜ ∩
          {ω | ReachAvoid (primalGraph ω) v a c}ᶜ ∩
          {ω | ReachAvoid (primalGraph ω) v b c}ᶜ := by
    ext ω
    simp only [mem_ofPred_eq, IsGlobalTrif, mem_iUnion, mem_inter_iff, mem_compl_iff]
    constructor
    · rintro ⟨a, b, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
      exact ⟨a, b, c, ⟨h7, h8, h9⟩, ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h10⟩, h11⟩, h12⟩⟩
    · rintro ⟨a, b, c, ⟨h7, h8, h9⟩, ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h10⟩, h11⟩, h12⟩⟩
      exact ⟨a, b, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  rw [heq]
  refine MeasurableSet.iUnion fun a => MeasurableSet.iUnion fun b =>
    MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun _ => ?_
  exact ((((((((measurableSet_reachable v a).inter (measurableSet_reachable v b)).inter
    (measurableSet_reachable v c)).inter (measurableSet_infConnAvoid v a)).inter
    (measurableSet_infConnAvoid v b)).inter (measurableSet_infConnAvoid v c)).inter
    (measurableSet_reachAvoid v a b).compl).inter
    (measurableSet_reachAvoid v a c).compl).inter
    (measurableSet_reachAvoid v b c).compl

/-! ### Section 5: Burton-Keane Uniqueness (`P {HasAtLeastKInfClusters 2} = 0`) -/

private def shiftVert (s p : ℤ × ℤ) : ℤ × ℤ := (p.1 + s.1, p.2 + s.2)

private def shiftIso (s : ℤ × ℤ) (ω : Config) : primalGraph (shiftConfig s ω) ≃g primalGraph ω where
  toFun := shiftVert s
  invFun p := (p.1 - s.1, p.2 - s.2)
  left_inv p := by ext <;> simp [shiftVert]
  right_inv p := by ext <;> simp [shiftVert]
  map_rel_iff' := by
    rintro ⟨px, py⟩ ⟨qx, qy⟩
    change (primalGraph ω).Adj (shiftVert s (px, py)) (shiftVert s (qx, qy)) ↔
      (primalGraph (shiftConfig s ω)).Adj (px, py) (qx, qy)
    constructor
    · rintro ⟨b, hb, hbp⟩
      refine ⟨(shiftBond s).symm b, ?_, ?_⟩
      · simpa [shiftConfig] using hb
      · rcases b with ⟨(_ | _), u, v⟩ <;> rcases hbp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
          simp only [bondU, bondV, shiftVert, shiftBond, Equiv.coe_fn_symm_mk, Prod.mk.injEq] at h1 h2 ⊢
        · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
        · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · rintro ⟨b, hb, hbp⟩
      refine ⟨shiftBond s b, hb, ?_⟩
      rcases b with ⟨(_ | _), u, v⟩ <;> rcases hbp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [bondU, bondV, shiftVert, shiftBond, Equiv.coe_fn_mk, Prod.mk.injEq] at h1 h2 ⊢
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma reachable_shiftConfig (s : ℤ × ℤ) (ω : Config) (p q : ℤ × ℤ) :
    (primalGraph (shiftConfig s ω)).Reachable p q ↔
      (primalGraph ω).Reachable (shiftVert s p) (shiftVert s q) := by
  let e := shiftIso s ω
  constructor
  · rintro ⟨w⟩; exact ⟨w.map e.toHom⟩
  · rintro ⟨w⟩
    have h1 : e.symm (shiftVert s p) = p := e.symm_apply_apply p
    have h2 : e.symm (shiftVert s q) = q := e.symm_apply_apply q
    exact ⟨(w.map e.symm.toHom).copy h1 h2⟩

private lemma infConn_shiftConfig (s : ℤ × ℤ) (ω : Config) (p : ℤ × ℤ) :
    InfConn (shiftConfig s ω) p ↔ InfConn ω (shiftVert s p) := by
  simp only [infConn_iff, reachable_shiftConfig]
  constructor
  · intro h n
    obtain ⟨w, hw, hr⟩ := h (n + s.1.natAbs + s.2.natAbs)
    refine ⟨shiftVert s w, ?_, hr⟩
    have h1 : |s.1| = (s.1.natAbs : ℤ) := Int.abs_eq_natAbs _
    have h2 : |s.2| = (s.2.natAbs : ℤ) := Int.abs_eq_natAbs _
    simp only [shiftVert]
    rcases hw with hx | hy
    · left; have := abs_add_le (w.1 + s.1) (-s.1); rw [add_neg_cancel_right, abs_neg] at this; omega
    · right; have := abs_add_le (w.2 + s.2) (-s.2); rw [add_neg_cancel_right, abs_neg] at this; omega
  · intro h n
    obtain ⟨w, hw, hr⟩ := h (n + s.1.natAbs + s.2.natAbs)
    let w' : ℤ × ℤ := (w.1 - s.1, w.2 - s.2)
    have hsw : shiftVert s w' = w := by ext <;> simp [shiftVert, w']
    refine ⟨w', ?_, hsw.symm ▸ hr⟩
    have h1 : |s.1| = (s.1.natAbs : ℤ) := Int.abs_eq_natAbs _
    have h2 : |s.2| = (s.2.natAbs : ℤ) := Int.abs_eq_natAbs _
    simp only [w']
    rcases hw with hx | hy
    · left; have := abs_add_le (w.1 - s.1) s.1; rw [sub_add_cancel] at this; omega
    · right; have := abs_add_le (w.2 - s.2) s.2; rw [sub_add_cancel] at this; omega

private lemma reachAvoid_shiftConfig (s : ℤ × ℤ) (ω : Config) (v x y : ℤ × ℤ) :
    ReachAvoid (primalGraph (shiftConfig s ω)) v x y ↔
      ReachAvoid (primalGraph ω) (shiftVert s v) (shiftVert s x) (shiftVert s y) := by
  constructor
  · rintro ⟨hx, hy, p, hp⟩
    have hnot : (shiftIso s ω).toHom v ∉ (p.map (shiftIso s ω).toHom).support := by
      rw [SimpleGraph.Walk.support_map, List.mem_map]
      rintro ⟨z, hz, hzv⟩
      exact hp (((shiftIso s ω).injective hzv) ▸ hz)
    exact ⟨fun h => hx ((shiftIso s ω).injective h), fun h => hy ((shiftIso s ω).injective h),
      p.map (shiftIso s ω).toHom, hnot⟩
  · rintro ⟨hx, hy, p, hp⟩
    have h1 : (shiftIso s ω).symm (shiftVert s x) = x := (shiftIso s ω).symm_apply_apply x
    have h2 : (shiftIso s ω).symm (shiftVert s y) = y := (shiftIso s ω).symm_apply_apply y
    refine ⟨fun h => hx (congrArg (shiftIso s ω) h), fun h => hy (congrArg (shiftIso s ω) h),
      (p.map (shiftIso s ω).symm.toHom).copy h1 h2, ?_⟩
    intro hmem
    rw [SimpleGraph.Walk.support_copy, SimpleGraph.Walk.support_map, List.mem_map] at hmem
    rcases hmem with ⟨z, hz, hzv⟩
    have hze : z = shiftVert s v := by
      have := congrArg (shiftIso s ω) hzv
      exact (shiftIso s ω).apply_symm_apply z ▸ this
    exact hp (hze ▸ hz)

private lemma infConnAvoid_shiftConfig (s : ℤ × ℤ) (ω : Config) (v a : ℤ × ℤ) :
    InfConnAvoid (shiftConfig s ω) v a ↔ InfConnAvoid ω (shiftVert s v) (shiftVert s a) := by
  simp only [InfConnAvoid, reachAvoid_shiftConfig]
  constructor
  · intro h n
    obtain ⟨w, hw, hr⟩ := h (n + s.1.natAbs + s.2.natAbs)
    refine ⟨shiftVert s w, ?_, hr⟩
    have h1 : |s.1| = (s.1.natAbs : ℤ) := Int.abs_eq_natAbs _
    have h2 : |s.2| = (s.2.natAbs : ℤ) := Int.abs_eq_natAbs _
    simp only [shiftVert]
    rcases hw with hx | hy
    · left; have := abs_add_le (w.1 + s.1) (-s.1); rw [add_neg_cancel_right, abs_neg] at this; omega
    · right; have := abs_add_le (w.2 + s.2) (-s.2); rw [add_neg_cancel_right, abs_neg] at this; omega
  · intro h n
    obtain ⟨w, hw, hr⟩ := h (n + s.1.natAbs + s.2.natAbs)
    let w' : ℤ × ℤ := (w.1 - s.1, w.2 - s.2)
    have hsw : shiftVert s w' = w := by ext <;> simp [shiftVert, w']
    refine ⟨w', ?_, hsw.symm ▸ hr⟩
    have h1 : |s.1| = (s.1.natAbs : ℤ) := Int.abs_eq_natAbs _
    have h2 : |s.2| = (s.2.natAbs : ℤ) := Int.abs_eq_natAbs _
    simp only [w']
    rcases hw with hx | hy
    · left; have := abs_add_le (w.1 - s.1) s.1; rw [sub_add_cancel] at this; omega
    · right; have := abs_add_le (w.2 - s.2) s.2; rw [sub_add_cancel] at this; omega

private lemma isGlobalTrif_shiftConfig (s : ℤ × ℤ) (ω : Config) (v : ℤ × ℤ) :
    IsGlobalTrif (shiftConfig s ω) v ↔ IsGlobalTrif ω (shiftVert s v) := by
  let e := shiftIso s ω
  constructor
  · rintro ⟨a, b, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    exact ⟨shiftVert s a, shiftVert s b, shiftVert s c,
      (reachable_shiftConfig s ω v a).mp h1, (reachable_shiftConfig s ω v b).mp h2,
      (reachable_shiftConfig s ω v c).mp h3, (infConnAvoid_shiftConfig s ω v a).mp h4,
      (infConnAvoid_shiftConfig s ω v b).mp h5, (infConnAvoid_shiftConfig s ω v c).mp h6,
      fun h => h7 (e.injective h), fun h => h8 (e.injective h), fun h => h9 (e.injective h),
      mt (reachAvoid_shiftConfig s ω v a b).mpr h10,
      mt (reachAvoid_shiftConfig s ω v a c).mpr h11,
      mt (reachAvoid_shiftConfig s ω v b c).mpr h12⟩
  · rintro ⟨a, b, c, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
    let a' := e.symm a; let b' := e.symm b; let c' := e.symm c
    have ha : shiftVert s a' = a := e.apply_symm_apply a
    have hb : shiftVert s b' = b := e.apply_symm_apply b
    have hc : shiftVert s c' = c := e.apply_symm_apply c
    exact ⟨a', b', c',
      (reachable_shiftConfig s ω v a').mpr (ha.symm ▸ h1),
      (reachable_shiftConfig s ω v b').mpr (hb.symm ▸ h2),
      (reachable_shiftConfig s ω v c').mpr (hc.symm ▸ h3),
      (infConnAvoid_shiftConfig s ω v a').mpr (ha.symm ▸ h4),
      (infConnAvoid_shiftConfig s ω v b').mpr (hb.symm ▸ h5),
      (infConnAvoid_shiftConfig s ω v c').mpr (hc.symm ▸ h6),
      fun h => h7 (ha ▸ congrArg (shiftVert s) h),
      fun h => h8 (hb ▸ congrArg (shiftVert s) h),
      fun h => h9 (hc ▸ congrArg (shiftVert s) h),
      mt (reachAvoid_shiftConfig s ω v a' b').mp (ha.symm ▸ hb.symm ▸ h10),
      mt (reachAvoid_shiftConfig s ω v a' c').mp (ha.symm ▸ hc.symm ▸ h11),
      mt (reachAvoid_shiftConfig s ω v b' c').mp (hb.symm ▸ hc.symm ▸ h12)⟩

private lemma hasAtLeastKInfClusters_shiftConfig (k : ℕ) (s : ℤ × ℤ) (ω : Config) :
    HasAtLeastKInfClusters k (shiftConfig s ω) ↔ HasAtLeastKInfClusters k ω := by
  let e := shiftIso s ω
  constructor
  · rintro ⟨f, hf, hdisj⟩
    exact ⟨fun i => shiftVert s (f i), fun i => (infConn_shiftConfig s ω (f i)).mp (hf i),
      fun i j hij => mt (reachable_shiftConfig s ω (f i) (f j)).mpr (hdisj i j hij)⟩
  · rintro ⟨f, hf, hdisj⟩
    refine ⟨fun i => e.symm (f i), fun i => ?_, fun i j hij => ?_⟩
    · rw [infConn_shiftConfig]; change InfConn ω (e (e.symm (f i))); simpa using hf i
    · rw [reachable_shiftConfig]; change ¬ (primalGraph ω).Reachable (e (e.symm (f i))) (e (e.symm (f j)))
      simpa using hdisj i j hij

private lemma ergodic_hasAtLeastKInfClusters (k : ℕ) :
    P {ω | HasAtLeastKInfClusters k ω} = 0 ∨ P {ω | HasAtLeastKInfClusters k ω} = 1 :=
  ergodic_shift_x (measurableSet_hasAtLeastKInfClusters k)
    (by ext ω; exact hasAtLeastKInfClusters_shiftConfig k (1, 0) ω)

private lemma P_isGlobalTrif_eq (v : ℤ × ℤ) :
    P {ω | IsGlobalTrif ω v} = P {ω | IsGlobalTrif ω (0, 0)} := by
  have hpre : shiftConfig v ⁻¹' {ω | IsGlobalTrif ω (0, 0)} = {ω | IsGlobalTrif ω v} := by
    ext ω
    have h0 : shiftVert v (0, 0) = v := by ext <;> simp [shiftVert]
    change IsGlobalTrif (shiftConfig v ω) (0, 0) ↔ IsGlobalTrif ω v
    rw [isGlobalTrif_shiftConfig, h0]
  rw [← hpre, (measurePreserving_shiftConfig v).measure_preimage
    (measurableSet_isGlobalTrif (0, 0)).nullMeasurableSet]

private lemma measure_inter_eq_one {A B : Set Config} (hAm : MeasurableSet A) (hBm : MeasurableSet B)
    (hA : P A = 1) (hB : P B = 1) : P (A ∩ B) = 1 := by
  have hAc : P Aᶜ = 0 := by
    rw [measure_compl hAm (measure_ne_top P A), measure_univ, hA, tsub_self]
  have hBc : P Bᶜ = 0 := by
    rw [measure_compl hBm (measure_ne_top P B), measure_univ, hB, tsub_self]
  have hABc : P (A ∩ B)ᶜ = 0 := by
    rw [compl_inter]
    exact le_antisymm ((measure_union_le Aᶜ Bᶜ).trans (by rw [hAc, hBc, add_zero])) bot_le
  have h := measure_compl (hAm.inter hBm) (measure_ne_top P _)
  rw [hABc, measure_univ] at h
  have hle : P (A ∩ B) ≤ 1 := prob_le_one
  exact le_antisymm hle (tsub_eq_zero_iff_le.mp h.symm)

private lemma exists_pos_of_iUnion_pos {E : ℕ → Set Config} (hpos : 0 < P (⋃ n, E n)) :
    ∃ n : ℕ, 0 < P (E n) := by
  by_contra h
  push Not at h
  have h0 : ∀ n, P (E n) = 0 := fun n => nonpos_iff_eq_zero.mp (h n)
  have hle : P (⋃ n, E n) ≤ 0 := (measure_iUnion_le E).trans (by simp [h0])
  exact not_lt_of_ge hle hpos

private lemma exists_pos_of_biUnion_finset_pos {α : Type*} {S : Finset α} {E : α → Set Config}
    (hpos : 0 < P (⋃ x ∈ S, E x)) : ∃ x ∈ S, 0 < P (E x) := by
  by_contra h
  push Not at h
  have h0 : ∀ x ∈ S, P (E x) = 0 := fun x hx => nonpos_iff_eq_zero.mp (h x hx)
  have hle : P (⋃ x ∈ S, E x) ≤ 0 :=
    (measure_biUnion_finset_le S E).trans (by rw [Finset.sum_eq_zero h0])
  exact not_lt_of_ge hle hpos

private lemma horiz_reachable (R : ℤ) (y : ℤ) (hy : -R ≤ y ∧ y ≤ R) :
    ∀ (k : ℕ) (x₁ x₂ : ℤ), (x₂ - x₁).natAbs = k →
      -R ≤ x₁ ∧ x₁ ≤ R → -R ≤ x₂ ∧ x₂ ≤ R →
      (chainGraph (boxBonds R)).Reachable (x₁, y) (x₂, y) := by
  intro k
  induction k with
  | zero =>
    intro x₁ x₂ hk _ _
    have : x₁ = x₂ := by omega
    subst this; exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    intro x₁ x₂ hk hx₁ hx₂
    by_cases hlt : x₁ < x₂
    · have hadj : (chainGraph (boxBonds R)).Adj (x₁, y) (x₁ + 1, y) := by
        refine ⟨(false, (x₁, y)), (mem_boxBonds_iff R _).mpr ⟨(mem_box_iff R _).mpr ?_,
          (mem_box_iff R _).mpr ?_⟩, Or.inl ⟨rfl, rfl⟩⟩ <;> simp [bondU, bondV] <;> omega
      exact (SimpleGraph.Walk.cons hadj .nil).reachable.trans
        (ih (x₁ + 1) x₂ (by omega) ⟨by omega, by omega⟩ hx₂)
    · have hgt : x₂ < x₁ := by omega
      have hadj : (chainGraph (boxBonds R)).Adj (x₁, y) (x₁ - 1, y) := by
        refine ⟨(false, (x₁ - 1, y)), (mem_boxBonds_iff R _).mpr ⟨(mem_box_iff R _).mpr ?_,
          (mem_box_iff R _).mpr ?_⟩, Or.inr ⟨rfl, by simp [bondV]⟩⟩ <;> simp [bondU, bondV] <;> omega
      exact (SimpleGraph.Walk.cons hadj .nil).reachable.trans
        (ih (x₁ - 1) x₂ (by omega) ⟨by omega, by omega⟩ hx₂)

private lemma vert_reachable (R : ℤ) (x : ℤ) (hx : -R ≤ x ∧ x ≤ R) :
    ∀ (k : ℕ) (y₁ y₂ : ℤ), (y₂ - y₁).natAbs = k →
      -R ≤ y₁ ∧ y₁ ≤ R → -R ≤ y₂ ∧ y₂ ≤ R →
      (chainGraph (boxBonds R)).Reachable (x, y₁) (x, y₂) := by
  intro k
  induction k with
  | zero =>
    intro y₁ y₂ hk _ _
    have : y₁ = y₂ := by omega
    subst this; exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    intro y₁ y₂ hk hy₁ hy₂
    by_cases hlt : y₁ < y₂
    · have hadj : (chainGraph (boxBonds R)).Adj (x, y₁) (x, y₁ + 1) := by
        refine ⟨(true, (x, y₁)), (mem_boxBonds_iff R _).mpr ⟨(mem_box_iff R _).mpr ?_,
          (mem_box_iff R _).mpr ?_⟩, Or.inl ⟨rfl, rfl⟩⟩ <;> simp [bondU, bondV] <;> omega
      exact (SimpleGraph.Walk.cons hadj .nil).reachable.trans
        (ih (y₁ + 1) y₂ (by omega) ⟨by omega, by omega⟩ hy₂)
    · have hgt : y₂ < y₁ := by omega
      have hadj : (chainGraph (boxBonds R)).Adj (x, y₁) (x, y₁ - 1) := by
        refine ⟨(true, (x, y₁ - 1)), (mem_boxBonds_iff R _).mpr ⟨(mem_box_iff R _).mpr ?_,
          (mem_box_iff R _).mpr ?_⟩, Or.inr ⟨rfl, by simp [bondV]⟩⟩ <;> simp [bondU, bondV] <;> omega
      exact (SimpleGraph.Walk.cons hadj .nil).reachable.trans
        (ih (y₁ - 1) y₂ (by omega) ⟨by omega, by omega⟩ hy₂)

private lemma box_connected (R : ℤ) {u v : ℤ × ℤ} (hu : u ∈ box R) (hv : v ∈ box R) :
    (chainGraph (boxBonds R)).Reachable u v := by
  have hu' := (mem_box_iff R u).mp hu
  have hv' := (mem_box_iff R v).mp hv
  exact (horiz_reachable R u.2 ⟨hu'.2.2.1, hu'.2.2.2⟩ (v.1 - u.1).natAbs u.1 v.1 rfl
    ⟨hu'.1, hu'.2.1⟩ ⟨hv'.1, hv'.2.1⟩).trans
    (vert_reachable R v.1 ⟨hv'.1, hv'.2.1⟩ (v.2 - u.2).natAbs u.2 v.2 rfl
    ⟨hu'.2.2.1, hu'.2.2.2⟩ ⟨hv'.2.2.1, hv'.2.2.2⟩)

private lemma burton_keane_not_exact_two (h2 : P {ω | HasAtLeastKInfClusters 2 ω} = 1)
    (h3 : P {ω | HasAtLeastKInfClusters 3 ω} = 0) : False := by
  have h3c : P {ω | HasAtLeastKInfClusters 3 ω}ᶜ = 1 := by
    rw [measure_compl (measurableSet_hasAtLeastKInfClusters 3) (measure_ne_top P _),
      measure_univ, h3, tsub_zero]
  have h23 : P ({ω | HasAtLeastKInfClusters 2 ω} ∩ {ω | HasAtLeastKInfClusters 3 ω}ᶜ) = 1 :=
    measure_inter_eq_one (measurableSet_hasAtLeastKInfClusters 2)
      (measurableSet_hasAtLeastKInfClusters 3).compl h2 h3c
  let A (R : ℕ) : Set Config :=
    (⋃ u ∈ box R, ⋃ v ∈ box R,
      {ω | InfConn ω u} ∩ {ω | InfConn ω v} ∩ {ω | (primalGraph ω).Reachable u v}ᶜ) ∩
    {ω | HasAtLeastKInfClusters 3 ω}ᶜ
  have hsub : {ω | HasAtLeastKInfClusters 2 ω} ∩ {ω | HasAtLeastKInfClusters 3 ω}ᶜ ⊆ ⋃ R : ℕ, A R := by
    rintro ω ⟨⟨f, hf, hdisj⟩, hnot3⟩
    let u := f 0; let v := f 1
    let R : ℕ := max (max u.1.natAbs u.2.natAbs) (max v.1.natAbs v.2.natAbs)
    refine mem_iUnion.mpr ⟨R, ?_, hnot3⟩
    have huR : u ∈ box R := by
      have h1 : |u.1| = (u.1.natAbs : ℤ) := Int.abs_eq_natAbs _
      have h2 : |u.2| = (u.2.natAbs : ℤ) := Int.abs_eq_natAbs _
      rw [mem_box_iff]; omega
    have hvR : v ∈ box R := by
      have h1 : |v.1| = (v.1.natAbs : ℤ) := Int.abs_eq_natAbs _
      have h2 : |v.2| = (v.2.natAbs : ℤ) := Int.abs_eq_natAbs _
      rw [mem_box_iff]; omega
    exact mem_iUnion₂.mpr ⟨u, huR, mem_iUnion₂.mpr ⟨v, hvR, ⟨hf 0, hf 1⟩, hdisj 0 1 (by decide)⟩⟩
  have hposU : 0 < P (⋃ R : ℕ, A R) := lt_of_lt_of_le (by simp [h23]) (measure_mono hsub)
  obtain ⟨R, hAR_pos⟩ := exists_pos_of_iUnion_pos hposU
  have hAR_meas : MeasurableSet (A R) :=
    (MeasurableSet.biUnion (box R).countable_toSet fun u _ =>
      MeasurableSet.biUnion (box R).countable_toSet fun v _ =>
        ((measurableSet_infConn u).inter (measurableSet_infConn v)).inter
          (measurableSet_reachable u v).compl).inter (measurableSet_hasAtLeastKInfClusters 3).compl
  have hrew : ∀ ω ∈ A R, rewire (boxBonds R) (fun _ => true) ω ∈ {ω | HasAtLeastKInfClusters 2 ω}ᶜ := by
    intro ω hω htwo
    rcases hω with ⟨huv, hnot3⟩
    obtain ⟨u, huR, hrest⟩ := mem_iUnion₂.mp huv
    obtain ⟨v, hvR, ⟨hu_inf, hv_inf⟩, huv_not⟩ := mem_iUnion₂.mp hrest
    let ω' := rewire (boxBonds R) (fun _ => true) ω
    have hleG : primalGraph ω ≤ primalGraph ω' := by
      intro x y ⟨b, hb, hbp⟩
      refine ⟨b, ?_, hbp⟩
      by_cases hR : b ∈ boxBonds R <;> simp [ω', rewire, hR, hb]
    have hbox_le : chainGraph (boxBonds R) ≤ primalGraph ω' := by
      intro x y ⟨b, hb, hbp⟩
      exact ⟨b, by simp [ω', rewire, hb], hbp⟩
    have hall : ∀ x : ℤ × ℤ, InfConn ω' x → (primalGraph ω').Reachable x u := by
      intro x hx
      by_cases hhit : ∃ z ∈ box R, (primalGraph ω').Reachable x z
      · obtain ⟨z, hzR, hxz⟩ := hhit
        exact hxz.trans ((box_connected R hzR huR).mono hbox_le)
      · -- If x never reaches box R in ω', then every walk from x in ω' avoids boxBonds R, hence is in ω!
        have hx_inf : InfConn ω x := by
          rw [infConn_iff] at hx ⊢
          intro n
          obtain ⟨w, hw, ⟨p⟩⟩ := hx n
          refine ⟨w, hw, ⟨?_⟩⟩
          have haux : ∀ {a b : ℤ × ℤ} (t : (primalGraph ω').Walk a b),
              (∀ z ∈ t.support, z ∉ box R) → (primalGraph ω).Walk a b := by
            intro a b t
            induction t with
            | nil => intro _; exact .nil
            | @cons a c b hadj t' ih =>
              intro hno
              have ha : a ∉ box R := hno a (by simp)
              have hadj' : (primalGraph ω).Adj a c := by
                obtain ⟨e, he, hbp⟩ := hadj
                have he_not : e ∉ boxBonds R := by
                  intro hmem
                  have ⟨hU, hV⟩ := (mem_boxBonds_iff R e).mp hmem
                  rcases hbp with ⟨rfl, _⟩ | ⟨_, rfl⟩
                  · exact ha hU
                  · exact ha hV
                exact ⟨e, by simpa [ω', rewire, he_not] using he, hbp⟩
              exact SimpleGraph.Walk.cons hadj' (ih fun z hz => hno z (by simp [hz]))
          exact haux p fun z hz hzR => hhit ⟨z, hzR, (p.takeUntil z hz).reachable⟩
        have hconn : (primalGraph ω).Reachable x u ∨ (primalGraph ω).Reachable x v := by
          by_contra hboth; push Not at hboth
          apply hnot3
          refine ⟨![u, v, x], ?_, ?_⟩
          · intro i; fin_cases i
            · exact hu_inf
            · exact hv_inf
            · exact hx_inf
          · intro i j hij
            fin_cases i <;> fin_cases j <;> simp_all only [Fin.mk_one, Fin.isValue,
              Matrix.cons_val_zero, Matrix.cons_val_one, ne_eq, not_true_eq_false]
            · exact huv_not
            · exact fun h => hboth.1 h.symm
            · exact fun h => huv_not h.symm
            · exact fun h => hboth.2 h.symm
            · exact hboth.1
            · exact hboth.2
        rcases hconn with hxu | hxv
        · exact hxu.mono hleG
        · exact (hxv.mono hleG).trans ((box_connected R hvR huR).mono hbox_le)
    obtain ⟨g, hg, hdisj⟩ := htwo
    exact hdisj 0 1 (by decide) ((hall (g 0) (hg 0)).trans (hall (g 1) (hg 1)).symm)
  have hfe := finite_energy (boxBonds R) (fun _ => true) hAR_meas hrew
  have h2c : P {ω | HasAtLeastKInfClusters 2 ω}ᶜ = 0 := by
    rw [measure_compl (measurableSet_hasAtLeastKInfClusters 2) (measure_ne_top P _),
      measure_univ, h2, tsub_self]
  rw [h2c] at hfe
  have hpos_lhs : 0 < ((2 : ℝ≥0∞)⁻¹) ^ (boxBonds R).card * P (A R) :=
    ENNReal.mul_pos (pow_ne_zero _ (by simp)) hAR_pos.ne'
  exact not_lt_of_ge hfe hpos_lhs

private noncomputable def F_int (R : ℤ) : Finset Bond :=
  (boxBonds R).filter (fun b => bondU b ∈ box (R - 1) ∨ bondV b ∈ box (R - 1))

private noncomputable def nonCornerBdy (R : ℤ) : Finset (ℤ × ℤ) :=
  (boxBdy R).filter (fun p => |p.1| < R ∨ |p.2| < R)

private def inward (R : ℤ) (a : ℤ × ℤ) : ℤ × ℤ :=
  if a.1 = -R then (-R + 1, a.2)
  else if a.1 = R then (R - 1, a.2)
  else if a.2 = -R then (a.1, -R + 1)
  else (a.1, R - 1)

private lemma inward_spec {R : ℤ} (hR : 2 ≤ R) {a : ℤ × ℤ} (ha : a ∈ nonCornerBdy R) :
    inward R a ∈ box (R - 1) ∧ a ∉ box (R - 1) ∧
      (chainGraph (F_int R)).Adj (inward R a) a := by
  simp only [nonCornerBdy, boxBdy, Finset.mem_filter, mem_box_iff] at ha
  rcases ha with ⟨⟨⟨h1, h2, h3, h4⟩, hside⟩, hnc⟩
  have ha_out : a ∉ box (R - 1) := by
    rw [mem_box_iff]
    rcases hside with hx | hy
    · rcases eq_or_eq_neg_of_abs_eq hx with h | h <;> omega
    · rcases eq_or_eq_neg_of_abs_eq hy with h | h <;> omega
  have h_in : inward R a ∈ box (R - 1) := by
    unfold inward; split_ifs with c1 c2 c3
    · rw [mem_box_iff]; have := abs_lt.mp (hnc.resolve_left (by rw [c1, abs_neg, abs_of_nonneg (by omega)]; omega)); omega
    · rw [mem_box_iff]; have := abs_lt.mp (hnc.resolve_left (by rw [c2, abs_of_nonneg (by omega)]; omega)); omega
    · rw [mem_box_iff]; have := abs_lt.mp (hnc.resolve_right (by rw [c3, abs_neg, abs_of_nonneg (by omega)]; omega)); omega
    · have hyR : a.2 = R := by
        rcases hside with hx | hy
        · rcases eq_or_eq_neg_of_abs_eq hx with h | h <;> omega
        · rcases eq_or_eq_neg_of_abs_eq hy with h | h <;> omega
      rw [mem_box_iff]; have := abs_lt.mp (hnc.resolve_right (by rw [hyR, abs_of_nonneg (by omega)]; omega)); omega
  refine ⟨h_in, ha_out, ?_⟩
  unfold inward; split_ifs with c1 c2 c3
  · refine ⟨(false, (-R, a.2)), Finset.mem_filter.mpr ⟨(mem_boxBonds_iff R _).mpr ⟨?_, ?_⟩, ?_⟩,
      Or.inr ⟨by ext <;> simp [bondU, c1], by simp [bondV]⟩⟩
    · rw [mem_box_iff]; simp [bondU]; omega
    · rw [mem_box_iff]; simp [bondV]; omega
    · right; simpa [inward, c1, bondV] using h_in
  · refine ⟨(false, (R - 1, a.2)), Finset.mem_filter.mpr ⟨(mem_boxBonds_iff R _).mpr ⟨?_, ?_⟩, ?_⟩,
      Or.inl ⟨rfl, by ext <;> simp [bondV, c2]⟩⟩
    · rw [mem_box_iff]; simp [bondU]; omega
    · rw [mem_box_iff]; simp [bondV]; omega
    · left; have hne : R ≠ -R := by omega
      simpa [inward, c1, c2, hne, bondU] using h_in
  · refine ⟨(true, (a.1, -R)), Finset.mem_filter.mpr ⟨(mem_boxBonds_iff R _).mpr ⟨?_, ?_⟩, ?_⟩,
      Or.inr ⟨by ext <;> simp [bondU, c3], by simp [bondV]⟩⟩
    · rw [mem_box_iff]; simp [bondU]; omega
    · rw [mem_box_iff]; simp [bondV]; omega
    · right; simpa [inward, c1, c2, c3, bondV] using h_in
  · have hyR : a.2 = R := by
      rcases hside with hx | hy
      · rcases eq_or_eq_neg_of_abs_eq hx with h | h <;> omega
      · rcases eq_or_eq_neg_of_abs_eq hy with h | h <;> omega
    refine ⟨(true, (a.1, R - 1)), Finset.mem_filter.mpr ⟨(mem_boxBonds_iff R _).mpr ⟨?_, ?_⟩, ?_⟩,
      Or.inl ⟨rfl, by ext <;> simp [bondV, hyR]⟩⟩
    · rw [mem_box_iff]; simp [bondU]; omega
    · rw [mem_box_iff]; simp [bondV]; omega
    · left; simpa [inward, c1, c2, c3, bondU] using h_in

private lemma bond_mem_F_int_of_mem_box {R : ℤ} {b : Bond}
    (h : bondU b ∈ box (R - 1) ∨ bondV b ∈ box (R - 1)) : b ∈ F_int R := by
  refine Finset.mem_filter.mpr ⟨(mem_boxBonds_iff R b).mpr ?_, h⟩
  rcases b with ⟨(_ | _), u, v⟩ <;> rcases h with h1 | h1 <;>
    simp only [bondU, bondV, mem_box_iff] at h1 ⊢ <;> constructor <;> omega

private lemma exists_last_in_box {ω : Config} {R : ℤ} (hR : 2 ≤ R) :
    ∀ (k : ℕ) {x z : ℤ × ℤ} (w : (primalGraph ω).Walk x z), w.length = k →
      x ∈ box (R - 1) → z ∉ box (R - 1) →
      ∃ a ∈ nonCornerBdy R, (primalGraph ω).Reachable x a ∧ (graphWithout ω (F_int R)).Reachable a z := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro x z w hlen hx hz
    cases w with
    | nil => exact absurd hx hz
    | @cons x c z hadj w' =>
      by_cases hc : c ∈ box (R - 1)
      · obtain ⟨a, ha, hca, haz⟩ := ih w'.length (by simp [← hlen]) w' rfl hc hz
        exact ⟨a, ha, (SimpleGraph.Walk.cons hadj .nil).reachable.trans hca, haz⟩
      · have hc_nc : c ∈ nonCornerBdy R := by
          have hx' := (mem_box_iff (R - 1) x).mp hx
          have hstep : (c.1 = x.1 + 1 ∧ c.2 = x.2) ∨ (c.1 = x.1 - 1 ∧ c.2 = x.2) ∨
              (c.1 = x.1 ∧ c.2 = x.2 + 1) ∨ (c.1 = x.1 ∧ c.2 = x.2 - 1) := by
            obtain ⟨⟨(_ | _), u, v⟩, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hadj <;> simp [bondU, bondV]
          rw [mem_box_iff] at hc
          simp only [nonCornerBdy, boxBdy, Finset.mem_filter, mem_box_iff]
          rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have hcx : c.1 = R := by omega
            refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩, Or.inl (by rw [hcx, abs_of_nonneg (by omega)])⟩,
              Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)⟩
          · have hcx : c.1 = -R := by omega
            refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩, Or.inl (by rw [hcx, abs_neg, abs_of_nonneg (by omega)])⟩,
              Or.inr (abs_lt.mpr ⟨by omega, by omega⟩)⟩
          · have hcy : c.2 = R := by omega
            refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩, Or.inr (by rw [hcy, abs_of_nonneg (by omega)])⟩,
              Or.inl (abs_lt.mpr ⟨by omega, by omega⟩)⟩
          · have hcy : c.2 = -R := by omega
            refine ⟨⟨⟨by omega, by omega, by omega, by omega⟩, Or.inr (by rw [hcy, abs_neg, abs_of_nonneg (by omega)])⟩,
              Or.inl (abs_lt.mpr ⟨by omega, by omega⟩)⟩
        by_cases hret : ∃ y ∈ w'.support, y ∈ box (R - 1)
        · obtain ⟨y, hy_supp, hy_box⟩ := hret
          let w₂ := w'.dropUntil y hy_supp
          have hlt : w₂.length < k := by
            have hle : w₂.length ≤ w'.length := by
              have hspec := SimpleGraph.Walk.take_spec w' hy_supp
              have := congrArg SimpleGraph.Walk.length hspec
              rw [SimpleGraph.Walk.length_append] at this
              dsimp only [w₂]; omega
            simp only [SimpleGraph.Walk.length_cons] at hlen; omega
          obtain ⟨a, ha, hya, haz⟩ := ih w₂.length hlt w₂ rfl hy_box hz
          exact ⟨a, ha, ((SimpleGraph.Walk.cons hadj (w'.takeUntil y hy_supp)).reachable).trans hya, haz⟩
        · push Not at hret
          refine ⟨c, hc_nc, (SimpleGraph.Walk.cons hadj .nil).reachable, ⟨?_⟩⟩
          have hlift : ∀ {p q : ℤ × ℤ} (t : (primalGraph ω).Walk p q),
              (∀ y ∈ t.support, y ∉ box (R - 1)) → (graphWithout ω (F_int R)).Walk p q := by
            intro p q t
            induction t with
            | nil => intro _; exact .nil
            | @cons p r q h1 t1 ih1 =>
              intro hno
              have hp : p ∉ box (R - 1) := hno p (by simp)
              have hr : r ∉ box (R - 1) := hno r (by simp)
              have h1' : (graphWithout ω (F_int R)).Adj p r := by
                obtain ⟨e, he, hbp⟩ := h1
                refine ⟨e, fun hmem => ?_, he, hbp⟩
                rcases (Finset.mem_filter.mp hmem).2 with hU | hV
                · rcases hbp with ⟨rfl, _⟩ | ⟨rfl, _⟩
                  · exact hp hU
                  · exact hr hU
                · rcases hbp with ⟨_, rfl⟩ | ⟨_, rfl⟩
                  · exact hr hV
                  · exact hp hV
              exact SimpleGraph.Walk.cons h1' (ih1 fun y hy => hno y (by simp [hy]))
          exact hlift w' hret

private lemma last_exit_nonCorner {ω : Config} {R : ℕ} (hR : 2 ≤ R) {u : ℤ × ℤ}
    (hu : u ∈ box ((R : ℤ) - 1)) (hinf : InfConn ω u) :
    ∃ a ∈ nonCornerBdy R, (primalGraph ω).Reachable u a ∧ InfConnWithout ω (F_int R) a := by
  by_contra hnone
  push Not at hnone
  have hbad : ∀ a ∈ nonCornerBdy R, (primalGraph ω).Reachable u a →
      ∃ n : ℕ, ∀ z : ℤ × ℤ, ((n : ℤ) ≤ |z.1| ∨ (n : ℤ) ≤ |z.2|) → ¬ (graphWithout ω (F_int R)).Reachable a z := by
    intro a ha hra
    have hni := hnone a ha hra
    unfold InfConnWithout at hni; push Not at hni; exact hni
  classical
  let N : ℕ := max (R + 1)
    ((nonCornerBdy R).sup fun a =>
      if h : a ∈ nonCornerBdy R ∧ (primalGraph ω).Reachable u a then (hbad a h.1 h.2).choose else 0)
  rw [infConn_iff] at hinf
  obtain ⟨z, hzN, ⟨w⟩⟩ := hinf N
  have hz_out : z ∉ box ((R : ℤ) - 1) := by
    rw [mem_box_iff]; intro hz
    have hz1 : |z.1| ≤ (R : ℤ) - 1 := abs_le.mpr ⟨hz.1, hz.2.1⟩
    have hz2 : |z.2| ≤ (R : ℤ) - 1 := abs_le.mpr ⟨hz.2.2.1, hz.2.2.2⟩
    have : (R : ℤ) + 1 ≤ (N : ℤ) := by exact_mod_cast le_max_left (R + 1) _
    omega
  obtain ⟨a, ha, hua, haz⟩ := exists_last_in_box (by omega : (2 : ℤ) ≤ R) w.length w rfl hu hz_out
  have hspec := (hbad a ha hua).choose_spec
  have hleN : (hbad a ha hua).choose ≤ N := by
    have h1 : (if h : a ∈ nonCornerBdy R ∧ (primalGraph ω).Reachable u a then (hbad a h.1 h.2).choose else 0) ≤
        (nonCornerBdy R).sup (fun a =>
          if h : a ∈ nonCornerBdy R ∧ (primalGraph ω).Reachable u a then (hbad a h.1 h.2).choose else 0) :=
      Finset.le_sup (f := fun a =>
        if h : a ∈ nonCornerBdy R ∧ (primalGraph ω).Reachable u a then (hbad a h.1 h.2).choose else 0) ha
    rw [dif_pos ⟨ha, hua⟩] at h1
    exact h1.trans (le_max_right _ _)
  have hzc : ((hbad a ha hua).choose : ℤ) ≤ |z.1| ∨ ((hbad a ha hua).choose : ℤ) ≤ |z.2| := by
    have : ((hbad a ha hua).choose : ℤ) ≤ (N : ℤ) := by exact_mod_cast hleN
    omega
  exact hspec z hzc haz

private lemma firstHit {V : Type*} [DecidableEq V] {G : SimpleGraph V} {x y : V}
    (w : G.Walk x y) (S : Finset V) (hy : y ∈ S) :
    ∃ v : V, ∃ hv : v ∈ w.support, v ∈ S ∧
      ∀ z ∈ (w.takeUntil v hv).support, z ∈ S → z = v := by
  induction w with
  | @nil a => exact ⟨a, SimpleGraph.Walk.start_mem_support _, hy, fun z hz _ => by simpa using hz⟩
  | @cons a b c hadj w' ih =>
    by_cases ha : a ∈ S
    · refine ⟨a, SimpleGraph.Walk.start_mem_support _, ha, fun z hz _ => ?_⟩
      simpa [SimpleGraph.Walk.takeUntil] using hz
    · obtain ⟨v, hv, hvS, hfirst⟩ := ih hy
      have hv_cons : v ∈ (SimpleGraph.Walk.cons hadj w').support := by simp [hv]
      have hav : a ≠ v := fun h => ha (h ▸ hvS)
      refine ⟨v, hv_cons, hvS, fun z hz hzS => ?_⟩
      rw [SimpleGraph.Walk.takeUntil_cons hv hav hadj] at hz
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
      rcases hz with rfl | hz'
      · exact absurd hzS ha
      · exact hfirst z hz' hzS

private lemma walkBonds_mem_endpoints {S : Finset Bond} {x y : ℤ × ℤ} (w : (chainGraph S).Walk x y)
    {e : Bond} (he : e ∈ walkBonds w) : bondU e ∈ w.support ∧ bondV e ∈ w.support := by
  induction w with
  | nil => simp [walkBonds] at he
  | @cons a b c hadj w' ih =>
    simp only [walkBonds, Finset.mem_insert] at he
    rcases he with rfl | he'
    · have hadj_ex : ∃ e0 ∈ S, (bondU e0 = a ∧ bondV e0 = b) ∨ (bondU e0 = b ∧ bondV e0 = a) := hadj
      obtain ⟨e0, _, hbp⟩ := hadj_ex
      rw [edgeBond_eq_of_endpoints hbp]
      have ha : a ∈ (SimpleGraph.Walk.cons hadj w').support := SimpleGraph.Walk.start_mem_support _
      have hb : b ∈ (SimpleGraph.Walk.cons hadj w').support := by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons]; right; exact SimpleGraph.Walk.start_mem_support w'
      rcases hbp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨h1.symm ▸ ha, h2.symm ▸ hb⟩
      · exact ⟨h1.symm ▸ hb, h2.symm ▸ ha⟩
    · exact ⟨by simp [(ih he').1], by simp [(ih he').2]⟩

private lemma walk_box_support {R : ℤ} {x y : ℤ × ℤ} (w : (chainGraph (boxBonds R)).Walk x y)
    (hx : x ∈ box R) : ∀ z ∈ w.support, z ∈ box R := by
  induction w with
  | nil => intro z hz; simp at hz; rwa [hz]
  | @cons a b c hadj w' ih =>
    intro z hz
    have hb : b ∈ box R := by
      obtain ⟨e, he, hbp⟩ := hadj
      have ⟨hU, hV⟩ := (mem_boxBonds_iff R e).mp he
      rcases hbp with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> assumption
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact hx
    · exact ih hb z hz'

private lemma walk_graphWithout_F_int_avoids_box {ω : Config} {R : ℤ} {x y : ℤ × ℤ}
    (w : (graphWithout ω (F_int R)).Walk x y) (hx : x ∉ box (R - 1)) :
    ∀ z ∈ w.support, z ∉ box (R - 1) := by
  induction w with
  | nil => intro z hz; simp at hz; rwa [hz]
  | @cons a b c hadj w' ih =>
    intro z hz
    have hb : b ∉ box (R - 1) := by
      obtain ⟨e, heF, _, hbp⟩ := hadj
      intro hb_in
      apply heF
      apply bond_mem_F_int_of_mem_box
      rcases hbp with ⟨_, rfl⟩ | ⟨rfl, _⟩
      · exact Or.inr hb_in
      · exact Or.inl hb_in
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact hx
    · exact ih hb z hz'

private lemma globalTrif_imp_isTrif_boxBdy {ω : Config} {M : ℕ} {v : ℤ × ℤ}
    (hv : v ∈ box ((M : ℤ) - 1)) (htrif : IsGlobalTrif ω v) :
    IsTrif (primalGraph ω) (boxBdy M) v := by
  have hv_lt : |v.1| < M ∧ |v.2| < M := by
    have hv' := (mem_box_iff ((M : ℤ) - 1) v).mp hv
    exact ⟨abs_lt.mpr ⟨by omega, by omega⟩, abs_lt.mpr ⟨by omega, by omega⟩⟩
  have hbranch : ∀ a : ℤ × ℤ, (primalGraph ω).Reachable v a → InfConnAvoid ω v a → a ≠ v →
      ∃ b ∈ boxBdy M, (primalGraph ω).Reachable v b ∧ b ≠ v ∧ ReachAvoid (primalGraph ω) v a b := by
    intro a hva hinf hav
    obtain ⟨z, hzM, _, hzv, w_az, hw_az⟩ := hinf M
    obtain ⟨p0⟩ := hva
    let p := p0.toPath
    cases hp : p.1 with
    | nil => exact absurd rfl hav
    | @cons _ c _ hadj p_tail =>
      have hnd := p.2.support_nodup
      rw [hp, SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
      have hv_not_tail : v ∉ p_tail.support := hnd.1
      have hcv : c ≠ v := fun h => hv_not_tail (h ▸ SimpleGraph.Walk.start_mem_support _)
      let q : (primalGraph ω).Walk c z := p_tail.append w_az
      have hq_no_v : v ∉ q.support := by
        intro hvq; rw [SimpleGraph.Walk.support_append, List.mem_append] at hvq
        rcases hvq with h1 | h2
        · exact hv_not_tail h1
        · exact hw_az (List.mem_of_mem_tail h2)
      have hex_bdy : ∀ {x y : ℤ × ℤ} (t : (primalGraph ω).Walk x y),
          x ∈ box M → ((M : ℤ) ≤ |y.1| ∨ (M : ℤ) ≤ |y.2|) → v ∉ t.support →
          ∃ b ∈ boxBdy M, ∃ t' : (primalGraph ω).Walk x b, v ∉ t'.support := by
        intro x y t
        induction t with
        | @nil x =>
          intro hx hy hnv
          have hx' := (mem_box_iff M x).mp hx
          have hx1 : |x.1| ≤ M := abs_le.mpr ⟨hx'.1, hx'.2.1⟩
          have hx2 : |x.2| ≤ M := abs_le.mpr ⟨hx'.2.2.1, hx'.2.2.2⟩
          exact ⟨x, Finset.mem_filter.mpr ⟨hx, by omega⟩, .nil, hnv⟩
        | @cons x r y h1 t1 ih1 =>
          intro hx hy hnv
          by_cases hx_bdy : |x.1| = M ∨ |x.2| = M
          · exact ⟨x, Finset.mem_filter.mpr ⟨hx, hx_bdy⟩, .nil, by
              intro h; simp at h; exact hnv (by simp [h])⟩
          · have hx' := (mem_box_iff M x).mp hx
            have hx1 : |x.1| < M := lt_of_le_of_ne (abs_le.mpr ⟨hx'.1, hx'.2.1⟩) (fun h => hx_bdy (Or.inl h))
            have hx2 : |x.2| < M := lt_of_le_of_ne (abs_le.mpr ⟨hx'.2.2.1, hx'.2.2.2⟩) (fun h => hx_bdy (Or.inr h))
            have hx1' := abs_lt.mp hx1; have hx2' := abs_lt.mp hx2
            have hr_box : r ∈ box M := by
              obtain ⟨⟨(_ | _), u, w0⟩, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h1 <;>
                simp only [bondU, bondV] at hx1' hx2' ⊢ <;> rw [mem_box_iff] <;> omega
            obtain ⟨b, hb, t', ht'⟩ := ih1 hr_box hy (fun hv1 => hnv (by simp [hv1]))
            refine ⟨b, hb, SimpleGraph.Walk.cons h1 t', fun hv1 => ?_⟩
            simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at hv1 hnv
            rcases hv1 with rfl | hv2
            · exact hnv (Or.inl rfl)
            · exact ht' hv2
      have hc_box : c ∈ box M := by
        have hv1 := abs_lt.mp hv_lt.1; have hv2 := abs_lt.mp hv_lt.2
        obtain ⟨⟨(_ | _), u, w0⟩, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hadj <;>
          simp only [bondU, bondV] at hv1 hv2 ⊢ <;> rw [mem_box_iff] <;> omega
      obtain ⟨b, hb, t', ht'⟩ := hex_bdy q hc_box hzM hq_no_v
      have hbv : b ≠ v := fun h => ht' (h ▸ SimpleGraph.Walk.end_mem_support t')
      refine ⟨b, hb, (SimpleGraph.Walk.cons hadj t').reachable, hbv, hav, hbv, p_tail.reverse.append t', ?_⟩
      intro hv1; rw [SimpleGraph.Walk.support_append, List.mem_append, SimpleGraph.Walk.support_reverse,
        List.mem_reverse] at hv1
      rcases hv1 with h1 | h2
      · exact hv_not_tail h1
      · exact ht' (List.mem_of_mem_tail h2)
  obtain ⟨a, b, c, hva, hvb, hvc, hia, hib, hic, hav, hbv, hcv, hab, hac, hbc⟩ := htrif
  obtain ⟨b₁, hb₁, hr₁, hne₁, ha₁⟩ := hbranch a hva hia hav
  obtain ⟨b₂, hb₂, hr₂, hne₂, hb₂'⟩ := hbranch b hvb hib hbv
  obtain ⟨b₃, hb₃, hr₃, hne₃, hc₃⟩ := hbranch c hvc hic hcv
  exact ⟨b₁, hb₁, b₂, hb₂, b₃, hb₃, hr₁, hr₂, hr₃, hne₁, hne₂, hne₃,
    fun h => hab (reachAvoid_trans _ ha₁ (reachAvoid_trans _ h (reachAvoid_symm _ hb₂'))),
    fun h => hac (reachAvoid_trans _ ha₁ (reachAvoid_trans _ h (reachAvoid_symm _ hc₃))),
    fun h => hbc (reachAvoid_trans _ hb₂' (reachAvoid_trans _ h (reachAvoid_symm _ hc₃)))⟩

private lemma burton_keane_no_three (h3 : P {ω | HasAtLeastKInfClusters 3 ω} = 1) : False := by
  classical
  -- Step 1: pick R ≥ 2 where 3 distinct infinite clusters hit box (R - 1) with positive probability.
  let B_R (R : ℕ) : Set Config :=
    if 2 ≤ R then
      ⋃ a ∈ nonCornerBdy R, ⋃ b ∈ nonCornerBdy R, ⋃ c ∈ nonCornerBdy R,
        ⋃ (_ : a ≠ b ∧ a ≠ c ∧ b ≠ c),
          {ω | InfConnWithout ω (F_int R) a} ∩ {ω | InfConnWithout ω (F_int R) b} ∩
          {ω | InfConnWithout ω (F_int R) c} ∩
          {ω | (graphWithout ω (F_int R)).Reachable a b}ᶜ ∩
          {ω | (graphWithout ω (F_int R)).Reachable a c}ᶜ ∩
          {ω | (graphWithout ω (F_int R)).Reachable b c}ᶜ
    else ∅
  have hsub : {ω | HasAtLeastKInfClusters 3 ω} ⊆ ⋃ R : ℕ, B_R R := by
    rintro ω ⟨f, hf, hdisj⟩
    let R : ℕ := max 2 (max (max (f 0).1.natAbs (f 0).2.natAbs)
      (max (max (f 1).1.natAbs (f 1).2.natAbs) (max (f 2).1.natAbs (f 2).2.natAbs)) + 1)
    have hR2 : 2 ≤ R := le_max_left _ _
    have hf_box : ∀ i : Fin 3, f i ∈ box ((R : ℤ) - 1) := by
      intro i
      have h1 : |(f i).1| = ((f i).1.natAbs : ℤ) := Int.abs_eq_natAbs _
      have h2 : |(f i).2| = ((f i).2.natAbs : ℤ) := Int.abs_eq_natAbs _
      have hR_ge : (f i).1.natAbs + 1 ≤ R ∧ (f i).2.natAbs + 1 ≤ R := by
        fin_cases i
        · exact ⟨(Nat.add_le_add_right ((le_max_left _ _).trans (le_max_left _ _)) 1).trans (le_max_right _ _),
            (Nat.add_le_add_right ((le_max_right _ _).trans (le_max_left _ _)) 1).trans (le_max_right _ _)⟩
        · exact ⟨(Nat.add_le_add_right (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) 1).trans (le_max_right _ _),
            (Nat.add_le_add_right (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)) 1).trans (le_max_right _ _)⟩
        · exact ⟨(Nat.add_le_add_right (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) 1).trans (le_max_right _ _),
            (Nat.add_le_add_right (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)) 1).trans (le_max_right _ _)⟩
      rw [mem_box_iff]
      have ha1 := abs_le.mp (show |(f i).1| ≤ (R : ℤ) - 1 by omega)
      have ha2 := abs_le.mp (show |(f i).2| ≤ (R : ℤ) - 1 by omega)
      exact ⟨ha1.1, ha1.2, ha2.1, ha2.2⟩
    obtain ⟨a, ha, hfa, hia⟩ := last_exit_nonCorner hR2 (hf_box 0) (hf 0)
    obtain ⟨b, hb, hfb, hib⟩ := last_exit_nonCorner hR2 (hf_box 1) (hf 1)
    obtain ⟨c, hc, hfc, hic⟩ := last_exit_nonCorner hR2 (hf_box 2) (hf 2)
    have hle := graphWithout_le_primal ω (F_int R)
    have hab : ¬ (graphWithout ω (F_int R)).Reachable a b := fun h =>
      hdisj 0 1 (by decide) ((hfa.trans (h.mono hle)).trans hfb.symm)
    have hac : ¬ (graphWithout ω (F_int R)).Reachable a c := fun h =>
      hdisj 0 2 (by decide) ((hfa.trans (h.mono hle)).trans hfc.symm)
    have hbc : ¬ (graphWithout ω (F_int R)).Reachable b c := fun h =>
      hdisj 1 2 (by decide) ((hfb.trans (h.mono hle)).trans hfc.symm)
    refine mem_iUnion.mpr ⟨R, ?_⟩
    simp only [B_R, hR2, ↓reduceIte]
    exact mem_iUnion₂.mpr ⟨a, ha, mem_iUnion₂.mpr ⟨b, hb, mem_iUnion₂.mpr ⟨c, hc,
      mem_iUnion.mpr ⟨⟨fun h => hab (h ▸ .refl a), fun h => hac (h ▸ .refl a), fun h => hbc (h ▸ .refl b)⟩,
        ⟨⟨⟨⟨⟨hia, hib⟩, hic⟩, hab⟩, hac⟩, hbc⟩⟩⟩⟩⟩
  have hposU : 0 < P (⋃ R : ℕ, B_R R) := lt_of_lt_of_le (by simp [h3]) (measure_mono hsub)
  obtain ⟨R, hBR_pos⟩ := exists_pos_of_iUnion_pos hposU
  have hR2 : 2 ≤ R := by by_contra h; simp [B_R, h] at hBR_pos
  simp only [B_R, hR2, ↓reduceIte] at hBR_pos
  obtain ⟨a, ha, hBR1⟩ := exists_pos_of_biUnion_finset_pos hBR_pos
  obtain ⟨b, hb, hBR2⟩ := exists_pos_of_biUnion_finset_pos hBR1
  obtain ⟨c, hc, hBR3⟩ := exists_pos_of_biUnion_finset_pos hBR2
  have hdist : a ≠ b ∧ a ≠ c ∧ b ≠ c := by
    by_contra h; simp [h] at hBR3
  let E : Set Config :=
    {ω | InfConnWithout ω (F_int R) a} ∩ {ω | InfConnWithout ω (F_int R) b} ∩
    {ω | InfConnWithout ω (F_int R) c} ∩
    {ω | (graphWithout ω (F_int R)).Reachable a b}ᶜ ∩
    {ω | (graphWithout ω (F_int R)).Reachable a c}ᶜ ∩
    {ω | (graphWithout ω (F_int R)).Reachable b c}ᶜ
  have hE_pos : 0 < P E := by simpa [E, hdist] using hBR3
  have hE_meas : MeasurableSet E :=
    (((((measurableSet_infConnWithout _ a).inter (measurableSet_infConnWithout _ b)).inter
      (measurableSet_infConnWithout _ c)).inter
      (measurableSet_reachable_without _ a b).compl).inter
      (measurableSet_reachable_without _ a c).compl).inter
      (measurableSet_reachable_without _ b c).compl
  -- Step 2: build the 3-leaf tree in F_int R centered at v₀ ∈ box (R - 1)!
  have hR2z : (2 : ℤ) ≤ R := by exact_mod_cast hR2
  obtain ⟨ha'_in, ha_out, hadj_a⟩ := inward_spec hR2z ha
  obtain ⟨hb'_in, hb_out, hadj_b⟩ := inward_spec hR2z hb
  obtain ⟨hc'_in, hc_out, hadj_c⟩ := inward_spec hR2z hc
  obtain ⟨p0⟩ := box_connected ((R : ℤ) - 1) ha'_in hb'_in
  let p := p0.toPath
  obtain ⟨q0⟩ := box_connected ((R : ℤ) - 1) hc'_in ha'_in
  let q := q0.toPath
  have ha'_on_p : inward R a ∈ p.1.support.toFinset :=
    List.mem_toFinset.mpr (SimpleGraph.Walk.start_mem_support _)
  obtain ⟨v₀, hv₀_q, hv₀_p_fin, hfirst⟩ := firstHit q.1 p.1.support.toFinset ha'_on_p
  have hv₀_p : v₀ ∈ p.1.support := List.mem_toFinset.mp hv₀_p_fin
  have hsub_F : chainGraph (boxBonds ((R : ℤ) - 1)) ≤ chainGraph (F_int R) := by
    intro x y ⟨e, he, hbp⟩
    exact ⟨e, bond_mem_F_int_of_mem_box (Or.inl ((mem_boxBonds_iff _ e).mp he).1), hbp⟩
  let Pa : (chainGraph (F_int R)).Walk v₀ a :=
    ((p.1.takeUntil v₀ hv₀_p).reverse.mapLe hsub_F).append (SimpleGraph.Walk.cons hadj_a .nil)
  let Pb : (chainGraph (F_int R)).Walk v₀ b :=
    ((p.1.dropUntil v₀ hv₀_p).mapLe hsub_F).append (SimpleGraph.Walk.cons hadj_b .nil)
  let Pc : (chainGraph (F_int R)).Walk v₀ c :=
    ((q.1.takeUntil v₀ hv₀_q).reverse.mapLe hsub_F).append (SimpleGraph.Walk.cons hadj_c .nil)
  have hPa_supp : ∀ z, z ∈ Pa.support ↔ z ∈ (p.1.takeUntil v₀ hv₀_p).support ∨ z = a := by
    intro z
    simp only [Pa, SimpleGraph.Walk.support_append, List.mem_append, SimpleGraph.Walk.mapLe,
      SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_singleton, SimpleGraph.Hom.coe_ofLE,
      List.map_id, List.mem_reverse]
  have hPb_supp : ∀ z, z ∈ Pb.support ↔ z ∈ (p.1.dropUntil v₀ hv₀_p).support ∨ z = b := by
    intro z
    simp only [Pb, SimpleGraph.Walk.support_append, List.mem_append, SimpleGraph.Walk.mapLe,
      SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_singleton, SimpleGraph.Hom.coe_ofLE,
      List.map_id]
  have hPc_supp : ∀ z, z ∈ Pc.support ↔ z ∈ (q.1.takeUntil v₀ hv₀_q).support ∨ z = c := by
    intro z
    simp only [Pc, SimpleGraph.Walk.support_append, List.mem_append, SimpleGraph.Walk.mapLe,
      SimpleGraph.Walk.support_map, SimpleGraph.Walk.support_reverse, SimpleGraph.Walk.support_cons,
      SimpleGraph.Walk.support_nil, List.tail_cons, List.mem_singleton, SimpleGraph.Hom.coe_ofLE,
      List.map_id, List.mem_reverse]
  have hPa_in : ∀ z ∈ Pa.support, z ∈ box ((R : ℤ) - 1) ∨ z = a := by
    intro z hz
    rcases (hPa_supp z).mp hz with h1 | rfl
    · left; exact walk_box_support p.1 ha'_in z (SimpleGraph.Walk.support_takeUntil_subset_support _ _ h1)
    · right; rfl
  have hPb_in : ∀ z ∈ Pb.support, z ∈ box ((R : ℤ) - 1) ∨ z = b := by
    intro z hz
    rcases (hPb_supp z).mp hz with h1 | rfl
    · left; exact walk_box_support p.1 ha'_in z (SimpleGraph.Walk.support_dropUntil_subset_support _ _ h1)
    · right; rfl
  have hPc_in : ∀ z ∈ Pc.support, z ∈ box ((R : ℤ) - 1) ∨ z = c := by
    intro z hz
    rcases (hPc_supp z).mp hz with h1 | rfl
    · left; exact walk_box_support q.1 hc'_in z (SimpleGraph.Walk.support_takeUntil_subset_support _ _ h1)
    · right; rfl
  have hv₀_box : v₀ ∈ box ((R : ℤ) - 1) := walk_box_support p.1 ha'_in v₀ hv₀_p
  -- Pairwise disjointness of Pa, Pb, Pc away from v₀!
  have hdisj_ab : ∀ z, z ∈ Pa.support → z ∈ Pb.support → z = v₀ := by
    intro z hza hzb
    rcases (hPa_supp z).mp hza with h1 | hza_eq <;> rcases (hPb_supp z).mp hzb with h2 | hzb_eq
    · have hnd := p.2.support_nodup
      have hspec := SimpleGraph.Walk.take_spec p.1 hv₀_p
      have hsupp : p.1.support = (p.1.takeUntil v₀ hv₀_p).support ++ (p.1.dropUntil v₀ hv₀_p).support.tail := by
        rw [← SimpleGraph.Walk.support_append, hspec]
      rw [hsupp, List.nodup_append] at hnd
      by_contra hne
      have h2' : z ∈ (p.1.dropUntil v₀ hv₀_p).support.tail := by
        have hc0 := SimpleGraph.Walk.cons_tail_support (p.1.dropUntil v₀ hv₀_p)
        rw [← hc0, List.mem_cons] at h2; exact h2.resolve_left hne
      exact hnd.2.2 z h1 z h2' rfl
    · exact absurd (hzb_eq ▸ walk_box_support p.1 ha'_in z (SimpleGraph.Walk.support_takeUntil_subset_support _ _ h1)) hb_out
    · exact absurd (hza_eq ▸ walk_box_support p.1 ha'_in z (SimpleGraph.Walk.support_dropUntil_subset_support _ _ h2)) ha_out
    · exact absurd (hza_eq.symm.trans hzb_eq) hdist.1
  have hdisj_ac : ∀ z, z ∈ Pa.support → z ∈ Pc.support → z = v₀ := by
    intro z hza hzc
    rcases (hPa_supp z).mp hza with h1 | hza_eq <;> rcases (hPc_supp z).mp hzc with h2 | hzc_eq
    · exact hfirst z h2 (List.mem_toFinset.mpr (SimpleGraph.Walk.support_takeUntil_subset_support _ _ h1))
    · exact absurd (hzc_eq ▸ walk_box_support p.1 ha'_in z (SimpleGraph.Walk.support_takeUntil_subset_support _ _ h1)) hc_out
    · exact absurd (hza_eq ▸ walk_box_support q.1 hc'_in z (SimpleGraph.Walk.support_takeUntil_subset_support _ _ h2)) ha_out
    · exact absurd (hza_eq.symm.trans hzc_eq) hdist.2.1
  have hdisj_bc : ∀ z, z ∈ Pb.support → z ∈ Pc.support → z = v₀ := by
    intro z hzb hzc
    rcases (hPb_supp z).mp hzb with h1 | hzb_eq <;> rcases (hPc_supp z).mp hzc with h2 | hzc_eq
    · exact hfirst z h2 (List.mem_toFinset.mpr (SimpleGraph.Walk.support_dropUntil_subset_support _ _ h1))
    · exact absurd (hzc_eq ▸ walk_box_support p.1 ha'_in z (SimpleGraph.Walk.support_dropUntil_subset_support _ _ h1)) hc_out
    · exact absurd (hzb_eq ▸ walk_box_support q.1 hc'_in z (SimpleGraph.Walk.support_takeUntil_subset_support _ _ h2)) hb_out
    · exact absurd (hzb_eq.symm.trans hzc_eq) hdist.2.2
  let S_tree : Finset Bond := walkBonds Pa ∪ walkBonds Pb ∪ walkBonds Pc
  have hStree_sub : S_tree ⊆ F_int R :=
    Finset.union_subset (Finset.union_subset (walkBonds_subset Pa) (walkBonds_subset Pb)) (walkBonds_subset Pc)
  -- Step 3: Rewire F_int R to S_tree ⇒ v₀ becomes a global trifurcation point!
  have hrew : ∀ ω ∈ E, rewire (F_int R) (fun e => decide (e ∈ S_tree)) ω ∈ {ω | IsGlobalTrif ω v₀} := by
    intro ω hω
    rcases hω with ⟨⟨⟨⟨⟨hia, hib⟩, hic⟩, hnab⟩, hnac⟩, hnbc⟩
    let ω' := rewire (F_int R) (fun e => decide (e ∈ S_tree)) ω
    have hgw_eq : graphWithout ω' (F_int R) = graphWithout ω (F_int R) := by
      ext x y; simp only [graphWithout]
      exact exists_congr fun e => and_congr_right fun heF => by simp [ω', rewire, heF]
    have htree_le : chainGraph S_tree ≤ primalGraph ω' := by
      intro x y ⟨e, he, hbp⟩
      exact ⟨e, by simp [ω', rewire, hStree_sub he, he], hbp⟩
    have hPa_le : chainGraph (walkBonds Pa) ≤ primalGraph ω' := fun x y ⟨e, he, hbp⟩ =>
      htree_le ⟨e, Finset.mem_union_left _ (Finset.mem_union_left _ he), hbp⟩
    have hPb_le : chainGraph (walkBonds Pb) ≤ primalGraph ω' := fun x y ⟨e, he, hbp⟩ =>
      htree_le ⟨e, Finset.mem_union_left _ (Finset.mem_union_right _ he), hbp⟩
    have hPc_le : chainGraph (walkBonds Pc) ≤ primalGraph ω' := fun x y ⟨e, he, hbp⟩ =>
      htree_le ⟨e, Finset.mem_union_right _ he, hbp⟩
    have hwalk_in_self : ∀ {u v : ℤ × ℤ} (w : (chainGraph (F_int R)).Walk u v),
        (chainGraph (walkBonds w)).Walk u v := by
      intro u v w
      induction w with
      | nil => exact .nil
      | @cons x y z h1 w1 ih1 =>
        have h1' : (chainGraph (walkBonds (SimpleGraph.Walk.cons h1 w1))).Adj x y := by
          have he : edgeBond x y ∈ walkBonds (SimpleGraph.Walk.cons h1 w1) := by simp [walkBonds]
          have h1_ex : ∃ e ∈ F_int R, (bondU e = x ∧ bondV e = y) ∨ (bondU e = y ∧ bondV e = x) := h1
          obtain ⟨e, _, hbp⟩ := h1_ex
          exact ⟨e, (edgeBond_eq_of_endpoints hbp) ▸ he, hbp⟩
        have hsub1 : chainGraph (walkBonds w1) ≤ chainGraph (walkBonds (SimpleGraph.Walk.cons h1 w1)) :=
          fun p q ⟨e, he, hbp⟩ => ⟨e, Finset.mem_insert_of_mem he, hbp⟩
        exact SimpleGraph.Walk.cons h1' (ih1.mapLe hsub1)
    have hreach_a : (primalGraph ω').Reachable v₀ a := ((hwalk_in_self Pa).mapLe hPa_le).reachable
    have hreach_b : (primalGraph ω').Reachable v₀ b := ((hwalk_in_self Pb).mapLe hPb_le).reachable
    have hreach_c : (primalGraph ω').Reachable v₀ c := ((hwalk_in_self Pc).mapLe hPc_le).reachable
    have hinf_avoid : ∀ x, x ∉ box ((R : ℤ) - 1) → InfConnWithout ω (F_int R) x → InfConnAvoid ω' v₀ x := by
      intro x hx_out hx_inf n
      obtain ⟨z, hz, ⟨w⟩⟩ := hx_inf n
      rw [← hgw_eq] at w
      have hno_box := walk_graphWithout_F_int_avoids_box w hx_out
      have hnv : v₀ ∉ w.support := fun hv => hno_box v₀ hv hv₀_box
      have hxv : x ≠ v₀ := fun h => hx_out (h ▸ hv₀_box)
      have hzv : z ≠ v₀ := fun h => hnv (h ▸ SimpleGraph.Walk.end_mem_support w)
      exact ⟨z, hz, hxv, hzv, w.mapLe (graphWithout_le_primal ω' (F_int R)),
        by simpa [SimpleGraph.Walk.support_map] using hnv⟩
    -- Coloring helper: Comp x Px is closed under (primalGraph ω') \ {v₀}!
    have hsep : ∀ {x y : ℤ × ℤ} (Px : (chainGraph (F_int R)).Walk v₀ x),
        (∀ z ∈ Px.support, z ∈ box ((R : ℤ) - 1) ∨ z = x) →
        (∀ e ∈ S_tree, ∀ u, u ≠ v₀ → (bondU e = u ∨ bondV e = u) → u ∈ Px.support → e ∈ walkBonds Px) →
        (∀ z, z ∈ ({a, b, c} : Finset (ℤ × ℤ)) → z ≠ x → ¬ (graphWithout ω (F_int R)).Reachable x z) →
        x ∉ box ((R : ℤ) - 1) → y ∈ ({a, b, c} : Finset (ℤ × ℤ)) → y ≠ x → y ∉ Px.support →
        ¬ ReachAvoid (primalGraph ω') v₀ x y := by
      intro x y Px hPx_in hSe hno_other hx_out hy_abc hyx hy_notPx ⟨_, _, p_xy, hp_xy⟩
      let Comp : Set (ℤ × ℤ) := {z | z ≠ v₀ ∧ (z ∈ Px.support ∨ (graphWithout ω (F_int R)).Reachable x z)}
      have hclosed : ∀ u ∈ Comp, ∀ w, w ≠ v₀ → (primalGraph ω').Adj u w → w ∈ Comp := by
        intro u ⟨huv, hu⟩ w hwv ⟨e, he, hbp⟩
        refine ⟨hwv, ?_⟩
        have hu_end : bondU e = u ∨ bondV e = u := by rcases hbp with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp
        have hw_end : bondU e = w ∨ bondV e = w := by rcases hbp with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> simp
        by_cases heF : e ∈ F_int R
        · have heS : e ∈ S_tree := by
            simp only [ω', rewire, heF, ↓reduceIte, decide_eq_true_eq] at he; exact he
          have hu_in_Px : u ∈ Px.support := by
            rcases hu with h1 | h2
            · exact h1
            · obtain ⟨wu⟩ := h2
              have hu_out : u ∉ box ((R : ℤ) - 1) :=
                walk_graphWithout_F_int_avoids_box wu hx_out u (SimpleGraph.Walk.end_mem_support wu)
              have hu_abc : u ∈ ({a, b, c} : Finset (ℤ × ℤ)) := by
                simp only [S_tree, Finset.mem_union] at heS
                rcases heS with (he1 | he2) | he3
                · have hm : u ∈ Pa.support := by
                    rcases hu_end with rfl | rfl
                    · exact (walkBonds_mem_endpoints Pa he1).1
                    · exact (walkBonds_mem_endpoints Pa he1).2
                  have := (hPa_in u hm).resolve_left hu_out; simp [this]
                · have hm : u ∈ Pb.support := by
                    rcases hu_end with rfl | rfl
                    · exact (walkBonds_mem_endpoints Pb he2).1
                    · exact (walkBonds_mem_endpoints Pb he2).2
                  have := (hPb_in u hm).resolve_left hu_out; simp [this]
                · have hm : u ∈ Pc.support := by
                    rcases hu_end with rfl | rfl
                    · exact (walkBonds_mem_endpoints Pc he3).1
                    · exact (walkBonds_mem_endpoints Pc he3).2
                  have := (hPc_in u hm).resolve_left hu_out; simp [this]
              have hux : u = x := by
                by_contra hne; exact hno_other u hu_abc hne ⟨wu⟩
              exact hux ▸ SimpleGraph.Walk.end_mem_support Px
          have hePx : e ∈ walkBonds Px := hSe e heS u huv hu_end hu_in_Px
          left
          rcases hw_end with rfl | rfl
          · exact (walkBonds_mem_endpoints Px hePx).1
          · exact (walkBonds_mem_endpoints Px hePx).2
        · have hadj_out : (graphWithout ω (F_int R)).Adj u w :=
            ⟨e, heF, by simpa [ω', rewire, heF] using he, hbp⟩
          have hu_out : u ∉ box ((R : ℤ) - 1) := fun hin =>
            heF (bond_mem_F_int_of_mem_box (by rcases hu_end with rfl | rfl <;> [exact Or.inl hin; exact Or.inr hin]))
          have hxu : (graphWithout ω (F_int R)).Reachable x u := by
            rcases hu with h1 | h2
            · have hux : u = x := (hPx_in u h1).resolve_left hu_out
              exact hux.symm ▸ .refl x
            · exact h2
          right; exact hxu.trans (SimpleGraph.Walk.cons hadj_out .nil).reachable
      have hwalk_comp : ∀ {u w : ℤ × ℤ} (t : (primalGraph ω').Walk u w),
          u ∈ Comp → v₀ ∉ t.support → w ∈ Comp := by
        intro u w t
        induction t with
        | nil => intro hu _; exact hu
        | @cons u r w h1 t1 ih1 =>
          intro hu hnv
          have hrv : r ≠ v₀ := fun h => hnv (by
            rw [SimpleGraph.Walk.support_cons, List.mem_cons]; right; exact h ▸ SimpleGraph.Walk.start_mem_support t1)
          exact ih1 (hclosed u hu r hrv h1) (fun h => hnv (by simp [h]))
      have hx_comp : x ∈ Comp := ⟨fun h => hx_out (h ▸ hv₀_box), Or.inl (SimpleGraph.Walk.end_mem_support Px)⟩
      have hy_comp : y ∈ Comp := hwalk_comp p_xy hx_comp hp_xy
      rcases hy_comp.2 with h1 | h2
      · exact hy_notPx h1
      · exact hno_other y hy_abc hyx h2
    have hSe_a : ∀ e ∈ S_tree, ∀ u, u ≠ v₀ → (bondU e = u ∨ bondV e = u) → u ∈ Pa.support → e ∈ walkBonds Pa := by
      intro e heS u huv hu_end hu_Pa
      simp only [S_tree, Finset.mem_union] at heS
      rcases heS with (he1 | he2) | he3
      · exact he1
      · exfalso; apply huv; apply hdisj_ab u hu_Pa
        rcases hu_end with rfl | rfl
        · exact (walkBonds_mem_endpoints Pb he2).1
        · exact (walkBonds_mem_endpoints Pb he2).2
      · exfalso; apply huv; apply hdisj_ac u hu_Pa
        rcases hu_end with rfl | rfl
        · exact (walkBonds_mem_endpoints Pc he3).1
        · exact (walkBonds_mem_endpoints Pc he3).2
    have hSe_b : ∀ e ∈ S_tree, ∀ u, u ≠ v₀ → (bondU e = u ∨ bondV e = u) → u ∈ Pb.support → e ∈ walkBonds Pb := by
      intro e heS u huv hu_end hu_Pb
      simp only [S_tree, Finset.mem_union] at heS
      rcases heS with (he1 | he2) | he3
      · exfalso; apply huv; apply hdisj_ab u _ hu_Pb
        rcases hu_end with rfl | rfl
        · exact (walkBonds_mem_endpoints Pa he1).1
        · exact (walkBonds_mem_endpoints Pa he1).2
      · exact he2
      · exfalso; apply huv; apply hdisj_bc u hu_Pb
        rcases hu_end with rfl | rfl
        · exact (walkBonds_mem_endpoints Pc he3).1
        · exact (walkBonds_mem_endpoints Pc he3).2
    have hno_a : ∀ z ∈ ({a, b, c} : Finset (ℤ × ℤ)), z ≠ a → ¬ (graphWithout ω (F_int R)).Reachable a z := by
      intro z hz hne; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact absurd rfl hne
      · exact hnab
      · exact hnac
    have hno_b : ∀ z ∈ ({a, b, c} : Finset (ℤ × ℤ)), z ≠ b → ¬ (graphWithout ω (F_int R)).Reachable b z := by
      intro z hz hne; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact fun h => hnab h.symm
      · exact absurd rfl hne
      · exact hnbc
    have hb_notPa : b ∉ Pa.support := fun h => hb_out ((hPa_in b h).resolve_right hdist.1.symm)
    have hc_notPa : c ∉ Pa.support := fun h => hc_out ((hPa_in c h).resolve_right hdist.2.1.symm)
    have hc_notPb : c ∉ Pb.support := fun h => hc_out ((hPb_in c h).resolve_right hdist.2.2.symm)
    exact ⟨a, b, c, hreach_a, hreach_b, hreach_c,
      hinf_avoid a ha_out hia, hinf_avoid b hb_out hib, hinf_avoid c hc_out hic,
      fun h => ha_out (h ▸ hv₀_box), fun h => hb_out (h ▸ hv₀_box), fun h => hc_out (h ▸ hv₀_box),
      hsep Pa hPa_in hSe_a hno_a ha_out (by simp) hdist.1.symm hb_notPa,
      hsep Pa hPa_in hSe_a hno_a ha_out (by simp) hdist.2.1.symm hc_notPa,
      hsep Pb hPb_in hSe_b hno_b hb_out (by simp) hdist.2.2.symm hc_notPb⟩
  have hfe := finite_energy (F_int R) (fun e => decide (e ∈ S_tree)) hE_meas hrew
  have htrif_pos : 0 < P {ω | IsGlobalTrif ω (0, 0)} := by
    rw [← P_isGlobalTrif_eq v₀]
    exact lt_of_lt_of_le (ENNReal.mul_pos (pow_ne_zero _ (by simp)) hE_pos.ne') hfe
  let p_trif : ℝ≥0∞ := P {ω | IsGlobalTrif ω (0, 0)}
  have hcount : ∀ M : ℕ,
      ((box ((M : ℤ) - 1)).card : ℝ≥0∞) * p_trif ≤ ((boxBdy M).card : ℝ≥0∞) := by
    intro M
    have hsum : ∑ v ∈ box ((M : ℤ) - 1), P {ω | IsGlobalTrif ω v} =
        ((box ((M : ℤ) - 1)).card : ℝ≥0∞) * p_trif := by
      simp_rw [P_isGlobalTrif_eq, Finset.sum_const, nsmul_eq_mul]; rfl
    rw [← hsum]
    have hind : ∀ v ∈ box ((M : ℤ) - 1),
        P {ω | IsGlobalTrif ω v} = ∫⁻ ω, ({ω' | IsGlobalTrif ω' v}).indicator (1 : Config → ℝ≥0∞) ω ∂P := fun v _ =>
      (lintegral_indicator_one (measurableSet_isGlobalTrif v)).symm
    rw [Finset.sum_congr rfl hind, ← lintegral_finsetSum (box ((M : ℤ) - 1))
      (f := fun v ω => ({ω' | IsGlobalTrif ω' v}).indicator (1 : Config → ℝ≥0∞) ω)
      (fun v _ => measurable_const.indicator (measurableSet_isGlobalTrif v))]
    calc ∫⁻ ω, ∑ v ∈ box ((M : ℤ) - 1), ({ω' | IsGlobalTrif ω' v}).indicator 1 ω ∂P
        ≤ ∫⁻ _ω, ((boxBdy M).card : ℝ≥0∞) ∂P := by
          refine lintegral_mono fun ω => ?_
          let T := (box ((M : ℤ) - 1)).filter (fun v => IsGlobalTrif ω v)
          have hT_eq : (∑ v ∈ box ((M : ℤ) - 1), ({ω' | IsGlobalTrif ω' v}).indicator 1 ω) =
              (T.card : ℝ≥0∞) := by
            simp only [Set.indicator, Pi.one_apply, mem_ofPred_eq, T, Finset.sum_boole]
          rw [hT_eq]
          by_cases hne : T.Nonempty
          · have hbk := burton_keane_det (primalGraph ω) T.card (boxBdy M) T rfl
              (fun v hv => globalTrif_imp_isTrif_boxBdy (Finset.mem_filter.mp hv).1 (Finset.mem_filter.mp hv).2) hne
            exact Nat.cast_le.mpr (by omega : T.card ≤ (boxBdy M).card)
          · rw [Finset.not_nonempty_iff_eq_empty.mp hne]; simp
      _ = ((boxBdy M).card : ℝ≥0∞) := by simp [lintegral_const]
  have hbox_lb : ∀ M : ℕ, 2 ≤ M → M * M ≤ (box ((M : ℤ) - 1)).card := by
    intro M hM
    have hsub : Finset.Icc (0 : ℤ) ((M : ℤ) - 1) ×ˢ Finset.Icc (0 : ℤ) ((M : ℤ) - 1) ⊆
        box ((M : ℤ) - 1) := by
      intro p hp
      simp only [Finset.mem_product, Finset.mem_Icc] at hp
      rw [mem_box_iff]; omega
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_product, Int.card_Icc] at hcard
    have : ((M : ℤ) - 1 + 1 - 0).toNat = M := by omega
    rw [this] at hcard; exact hcard
  have hbdy_ub : ∀ M : ℕ, (boxBdy M).card ≤ 8 * M + 4 := by
    intro M
    let I := Finset.Icc (-(M : ℤ)) M
    have hsub : boxBdy M ⊆
        (I.image fun y => (-(M : ℤ), y)) ∪ (I.image fun y => ((M : ℤ), y)) ∪
        (I.image fun x => (x, -(M : ℤ))) ∪ (I.image fun x => (x, (M : ℤ))) := by
      intro p hp
      simp only [boxBdy, Finset.mem_filter, mem_box_iff] at hp
      rcases hp with ⟨⟨h1, h2, h3, h4⟩, hside⟩
      have hpx : p.1 ∈ I := Finset.mem_Icc.mpr ⟨h1, h2⟩
      have hpy : p.2 ∈ I := Finset.mem_Icc.mpr ⟨h3, h4⟩
      simp only [Finset.mem_union, Finset.mem_image]
      rcases hside with hx | hy
      · rcases eq_or_eq_neg_of_abs_eq hx with hx1 | hx2
        · left; left; right; exact ⟨p.2, hpy, Prod.ext hx1.symm rfl⟩
        · left; left; left; exact ⟨p.2, hpy, Prod.ext hx2.symm rfl⟩
      · rcases eq_or_eq_neg_of_abs_eq hy with hy1 | hy2
        · right; exact ⟨p.1, hpx, Prod.ext rfl hy1.symm⟩
        · left; right; exact ⟨p.1, hpx, Prod.ext rfl hy2.symm⟩
    have hIcard : I.card = 2 * M + 1 := by
      simp only [I, Int.card_Icc]; omega
    calc (boxBdy M).card
        ≤ ((I.image fun y => (-(M : ℤ), y)) ∪ (I.image fun y => ((M : ℤ), y)) ∪
            (I.image fun x => (x, -(M : ℤ))) ∪ (I.image fun x => (x, (M : ℤ)))).card :=
          Finset.card_le_card hsub
      _ ≤ (I.image fun y => (-(M : ℤ), y)).card + (I.image fun y => ((M : ℤ), y)).card +
            (I.image fun x => (x, -(M : ℤ))).card + (I.image fun x => (x, (M : ℤ))).card := by
          have h1 := Finset.card_union_le ((I.image fun y => (-(M : ℤ), y)) ∪
            (I.image fun y => ((M : ℤ), y)) ∪ (I.image fun x => (x, -(M : ℤ))))
            (I.image fun x => (x, (M : ℤ)))
          have h2 := Finset.card_union_le ((I.image fun y => (-(M : ℤ), y)) ∪
            (I.image fun y => ((M : ℤ), y))) (I.image fun x => (x, -(M : ℤ)))
          have h3 := Finset.card_union_le (I.image fun y => (-(M : ℤ), y))
            (I.image fun y => ((M : ℤ), y))
          omega
      _ ≤ I.card + I.card + I.card + I.card := by
          have := Finset.card_image_le (s := I) (f := fun y => (-(M : ℤ), y))
          have := Finset.card_image_le (s := I) (f := fun y => ((M : ℤ), y))
          have := Finset.card_image_le (s := I) (f := fun x => (x, -(M : ℤ)))
          have := Finset.card_image_le (s := I) (f := fun x => (x, (M : ℤ)))
          omega
      _ = 8 * M + 4 := by omega
  have hp_pos_r : 0 < p_trif.toReal := ENNReal.toReal_pos htrif_pos.ne' (measure_ne_top P _)
  let M : ℕ := max 2 (Nat.ceil (12 / p_trif.toReal) + 1)
  have hM2 : 2 ≤ M := le_max_left _ _
  have hM_big : 12 / p_trif.toReal < (M : ℝ) := by
    have h1 : 12 / p_trif.toReal ≤ (Nat.ceil (12 / p_trif.toReal) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (12 / p_trif.toReal) + 1 : ℕ) ≤ M := le_max_right _ _
    have h3 : ((Nat.ceil (12 / p_trif.toReal) + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast h2
    push_cast at h3; linarith
  have h12M : (12 : ℝ) < (M : ℝ) * p_trif.toReal := by
    rwa [div_lt_iff₀ hp_pos_r] at hM_big
  have hineq := hcount M
  have hineq_r := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hineq
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_natCast] at hineq_r
  have hlb_r : ((M : ℝ) * (M : ℝ)) ≤ ((box ((M : ℤ) - 1)).card : ℝ) := by
    exact_mod_cast hbox_lb M hM2
  have hub_r : ((boxBdy M).card : ℝ) ≤ 8 * (M : ℝ) + 4 := by
    exact_mod_cast hbdy_ub M
  have hM_ge2 : (2 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM2
  nlinarith

private theorem burton_keane : P {ω | HasAtLeastKInfClusters 2 ω} = 0 := by
  rcases ergodic_hasAtLeastKInfClusters 2 with h0 | h1
  · exact h0
  · exfalso
    rcases ergodic_hasAtLeastKInfClusters 3 with h30 | h31
    · exact burton_keane_not_exact_two h1 h30
    · exact burton_keane_no_three h31

/-! ### Section 6: Zhang's 4-Arm Proof of `θ(1/2) = 0` (`P {HasAtLeastKInfClusters 1} = 0`) -/

private def IsDecUnion (X : Set Config) : Prop :=
  ∃ E : ℕ → Set Config, X = ⋃ n, E n ∧ Monotone E ∧
    (∀ n, ∃ F : Finset Bond, ∃ T : Set (↥F → Bool), E n = cylinder (α := fun _ : Bond => Bool) F T) ∧
    (∀ n ω₁ ω₂, (∀ b, ω₁ b ≤ ω₂ b) → ω₂ ∈ E n → ω₁ ∈ E n)

private lemma harris_fkg_isDecUnion {X Y : Set Config} (hX : IsDecUnion X) (hY : IsDecUnion Y) :
    P X * P Y ≤ P (X ∩ Y) := by
  obtain ⟨E₁, rfl, hm₁, hc₁, hd₁⟩ := hX
  obtain ⟨E₂, rfl, hm₂, hc₂, hd₂⟩ := hY
  exact harris_fkg_iUnion_dec hm₁ hm₂ hc₁ hc₂ hd₁ hd₂

private lemma isDecUnion_inter {X Y : Set Config} (hX : IsDecUnion X) (hY : IsDecUnion Y) :
    IsDecUnion (X ∩ Y) := by
  classical
  obtain ⟨E₁, rfl, hm₁, hc₁, hd₁⟩ := hX
  obtain ⟨E₂, rfl, hm₂, hc₂, hd₂⟩ := hY
  refine ⟨fun n => E₁ n ∩ E₂ n, ?_, fun m n hmn => inter_subset_inter (hm₁ hmn) (hm₂ hmn), ?_, ?_⟩
  · ext ω; simp only [mem_inter_iff, mem_iUnion]
    exact ⟨fun ⟨⟨m, hm⟩, ⟨n, hn⟩⟩ => ⟨max m n, hm₁ (le_max_left m n) hm, hm₂ (le_max_right m n) hn⟩,
      fun ⟨n, h1, h2⟩ => ⟨⟨n, h1⟩, ⟨n, h2⟩⟩⟩
  · intro n
    obtain ⟨F₁, T₁, h1⟩ := hc₁ n; obtain ⟨F₂, T₂, h2⟩ := hc₂ n
    refine ⟨F₁ ∪ F₂, {x | (fun i : F₁ => x ⟨i.1, Finset.mem_union_left F₂ i.2⟩) ∈ T₁ ∧
      (fun j : F₂ => x ⟨j.1, Finset.mem_union_right F₁ j.2⟩) ∈ T₂}, ?_⟩
    dsimp only; rw [h1, h2]; ext ω; exact Iff.rfl
  · intro n ω₁ ω₂ h12 ⟨h1, h2⟩; exact ⟨hd₁ n ω₁ ω₂ h12 h1, hd₂ n ω₁ ω₂ h12 h2⟩

private lemma fkg_four_way {A₁ A₂ A₃ A₄ : Set Config}
    (h1 : IsDecUnion A₁ᶜ) (h2 : IsDecUnion A₂ᶜ) (h3 : IsDecUnion A₃ᶜ) (h4 : IsDecUnion A₄ᶜ)
    (heq12 : P A₁ᶜ = P A₂ᶜ) (heq13 : P A₁ᶜ = P A₃ᶜ) (heq14 : P A₁ᶜ = P A₄ᶜ) :
    (P A₁ᶜ) ^ 4 ≤ P (A₁ ∪ A₂ ∪ A₃ ∪ A₄)ᶜ := by
  have h12 : P A₁ᶜ * P A₂ᶜ ≤ P (A₁ᶜ ∩ A₂ᶜ) := harris_fkg_isDecUnion h1 h2
  have h34 : P A₃ᶜ * P A₄ᶜ ≤ P (A₃ᶜ ∩ A₄ᶜ) := harris_fkg_isDecUnion h3 h4
  have h1234 : P (A₁ᶜ ∩ A₂ᶜ) * P (A₃ᶜ ∩ A₄ᶜ) ≤ P ((A₁ᶜ ∩ A₂ᶜ) ∩ (A₃ᶜ ∩ A₄ᶜ)) :=
    harris_fkg_isDecUnion (isDecUnion_inter h1 h2) (isDecUnion_inter h3 h4)
  have hset : (A₁ᶜ ∩ A₂ᶜ) ∩ (A₃ᶜ ∩ A₄ᶜ) = (A₁ ∪ A₂ ∪ A₃ ∪ A₄)ᶜ := by
    ext ω; simp only [mem_inter_iff, mem_compl_iff, mem_union]; tauto
  rw [← hset]
  calc (P A₁ᶜ) ^ 4
      = (P A₁ᶜ * P A₁ᶜ) * (P A₁ᶜ * P A₁ᶜ) := by ring
    _ = (P A₁ᶜ * P A₂ᶜ) * (P A₃ᶜ * P A₄ᶜ) := by rw [← heq12, ← heq13, ← heq14]
    _ ≤ P (A₁ᶜ ∩ A₂ᶜ) * P (A₃ᶜ ∩ A₄ᶜ) := mul_le_mul' h12 h34
    _ ≤ P ((A₁ᶜ ∩ A₂ᶜ) ∩ (A₃ᶜ ∩ A₄ᶜ)) := h1234

private lemma isDecUnion_sideArm_compl (F : Finset Bond) (S : Finset (ℤ × ℤ)) :
    IsDecUnion {ω : Config | ∃ v ∈ S, InfConnWithout ω F v}ᶜ := by
  classical
  let N₀ : ℕ := S.sup (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs) + 1
  have hN₀ : ∀ v ∈ S, |v.1| < (N₀ : ℤ) ∧ |v.2| < (N₀ : ℤ) := by
    intro v hv
    have h1 : max v.1.natAbs v.2.natAbs ≤ S.sup (fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs) :=
      Finset.le_sup (f := fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs) hv
    have hx : |v.1| = (v.1.natAbs : ℤ) := Int.abs_eq_natAbs _
    have hy : |v.2| = (v.2.natAbs : ℤ) := Int.abs_eq_natAbs _
    dsimp only [N₀]; omega
  let E (n : ℕ) : Set Config := {ω | ∀ v ∈ S, ¬ ReachOut ω F v (n + N₀)}
  refine ⟨E, ?_, ?_, ?_, ?_⟩
  · ext ω
    simp only [mem_compl_iff, mem_ofPred_eq, mem_iUnion, E]
    constructor
    · intro hnot
      push Not at hnot
      have hbad : ∀ v ∈ S, ∃ n : ℕ, ¬ ReachOut ω F v (n + N₀) := by
        intro v hv
        have h1 := hnot v hv
        rw [infConnWithout_iff_forall_reachOut (hN₀ v hv)] at h1
        push Not at h1; exact h1
      let N : ℕ := S.sup fun v => if h : v ∈ S then (hbad v h).choose else 0
      refine ⟨N, fun v hv hreach => ?_⟩
      have hle : (hbad v hv).choose ≤ N := by
        have h1 : (if h : v ∈ S then (hbad v h).choose else 0) ≤ N :=
          Finset.le_sup (f := fun v => if h : v ∈ S then (hbad v h).choose else 0) hv
        rwa [dif_pos hv] at h1
      have hsub := reachOut_anti (by have := hN₀ v hv; omega) (Nat.add_le_add_right hle N₀) hreach
      exact (hbad v hv).choose_spec hsub
    · rintro ⟨n, hn⟩ ⟨v, hv, hinf⟩
      exact hn v hv ((infConnWithout_iff_forall_reachOut (hN₀ v hv)).mp hinf n)
  · intro m n hmn ω hω v hv hr
    exact hω v hv (reachOut_anti (by have := hN₀ v hv; omega) (Nat.add_le_add_right hmn N₀) hr)
  · intro n
    refine ⟨boxBonds ((n + N₀ : ℕ) : ℤ), isCylinder_of_depends_on (F := boxBonds ((n + N₀ : ℕ) : ℤ)) fun ω₁ ω₂ h => ?_⟩
    have hg : boxGraphWithout ω₁ F ((n + N₀ : ℕ) : ℤ) = boxGraphWithout ω₂ F ((n + N₀ : ℕ) : ℤ) := by
      ext p q; simp only [boxGraphWithout]
      exact exists_congr fun b => and_congr_right fun hb => by rw [h b hb]
    simp only [ReachOut, hg]
  · intro n ω₁ ω₂ h12 hω₂ v hv hr₁
    apply hω₂ v hv
    obtain ⟨w, hw, hr⟩ := hr₁
    have hle : boxGraphWithout ω₁ F ((n + N₀ : ℕ) : ℤ) ≤ boxGraphWithout ω₂ F ((n + N₀ : ℕ) : ℤ) := by
      intro p q ⟨b, hb1, hb2, hb3, hbp⟩
      have h2 : ω₂ b = true := by
        have hle_b := h12 b
        rw [hb3] at hle_b
        cases h : ω₂ b
        · exact absurd (h ▸ hle_b) (by decide)
        · rfl
      exact ⟨b, hb1, hb2, h2, hbp⟩
    exact ⟨w, hw, hr.mono hle⟩

private lemma measurableSet_sideArm (F : Finset Bond) (S : Finset (ℤ × ℤ)) :
    MeasurableSet {ω : Config | ∃ v ∈ S, InfConnWithout ω F v} := by
  have heq : {ω : Config | ∃ v ∈ S, InfConnWithout ω F v} =
      ⋃ v ∈ S, {ω | InfConnWithout ω F v} := by ext ω; simp
  rw [heq]
  exact MeasurableSet.biUnion S.countable_toSet fun v _ => measurableSet_infConnWithout F v

/-! #### Dual 4-fold symmetry on `box R` (`rotConfig`) -/

private lemma rotBond_mem_boxBonds (R : ℤ) (b : Bond) : rotBond b ∈ boxBonds R ↔ b ∈ boxBonds R := by
  rcases b with ⟨(_ | _), u, v⟩ <;>
    simp only [rotBond, Equiv.coe_fn_mk, mem_boxBonds_iff, mem_box_iff, bondU, bondV] <;> omega

private def rotIso (R : ℤ) (ω : Config) :
    graphWithout (rotConfig ω) (boxBonds R) ≃g graphWithout ω (boxBonds R) where
  toFun := rotVert
  invFun p := (p.2, -p.1)
  left_inv p := by ext <;> simp [rotVert]
  right_inv p := by ext <;> simp [rotVert]
  map_rel_iff' := by
    rintro ⟨px, py⟩ ⟨qx, qy⟩
    change (graphWithout ω (boxBonds R)).Adj (rotVert (px, py)) (rotVert (qx, qy)) ↔
      (graphWithout (rotConfig ω) (boxBonds R)).Adj (px, py) (qx, qy)
    constructor
    · rintro ⟨b, hbF, hb, hbp⟩
      refine ⟨rotBond.symm b, fun h => hbF (by have := (rotBond_mem_boxBonds R (rotBond.symm b)).mpr h; simpa using this),
        by simpa [rotConfig] using hb, ?_⟩
      rcases b with ⟨(_ | _), u, v⟩ <;> rcases hbp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [bondU, bondV, rotVert, rotBond, Equiv.coe_fn_symm_mk, Prod.mk.injEq] at h1 h2 ⊢
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · rintro ⟨b, hbF, hb, hbp⟩
      refine ⟨rotBond b, fun h => hbF ((rotBond_mem_boxBonds R b).mp h), hb, ?_⟩
      rcases b with ⟨(_ | _), u, v⟩ <;> rcases hbp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [bondU, bondV, rotVert, rotBond, Equiv.coe_fn_mk, Prod.mk.injEq] at h1 h2 ⊢
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma infConnWithout_rotConfig (R : ℤ) (ω : Config) (v : ℤ × ℤ) :
    InfConnWithout (rotConfig ω) (boxBonds R) v ↔ InfConnWithout ω (boxBonds R) (rotVert v) := by
  let e := rotIso R ω
  constructor
  · intro h n
    obtain ⟨w, hw, ⟨p⟩⟩ := h n
    refine ⟨rotVert w, ?_, ⟨p.map e.toHom⟩⟩
    simp only [rotVert, abs_neg]; exact hw.symm
  · intro h n
    obtain ⟨w, hw, ⟨p⟩⟩ := h n
    have h1 : e.symm (rotVert v) = v := e.symm_apply_apply v
    refine ⟨e.symm w, ?_, ⟨(p.map e.symm.toHom).copy h1 rfl⟩⟩
    change (n : ℤ) ≤ |w.2| ∨ (n : ℤ) ≤ |-w.1|
    rw [abs_neg]; exact hw.symm

private noncomputable def dualSideT (R : ℤ) : Finset (ℤ × ℤ) := (Finset.Icc (-R) R).image (fun x => (x, R))
private noncomputable def dualSideL (R : ℤ) : Finset (ℤ × ℤ) := (Finset.Icc (-R) R).image (fun y => (-R, y))
private noncomputable def dualSideB (R : ℤ) : Finset (ℤ × ℤ) := (Finset.Icc (-R) R).image (fun x => (x, -R))
private noncomputable def dualSideR (R : ℤ) : Finset (ℤ × ℤ) := (Finset.Icc (-R) R).image (fun y => (R, y))

private lemma P_sideArm_rot (R : ℤ) (S₁ S₂ : Finset (ℤ × ℤ)) (himg : S₁.image rotVert = S₂) :
    P {ω | ∃ v ∈ S₁, InfConnWithout ω (boxBonds R) v}ᶜ =
    P {ω | ∃ v ∈ S₂, InfConnWithout ω (boxBonds R) v}ᶜ := by
  have hpre : rotConfig ⁻¹' {ω | ∃ v ∈ S₁, InfConnWithout ω (boxBonds R) v}ᶜ =
      {ω | ∃ v ∈ S₂, InfConnWithout ω (boxBonds R) v}ᶜ := by
    ext ω
    simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨v, hv, hinf⟩
      exact ⟨rotVert v, himg ▸ Finset.mem_image_of_mem _ hv, (infConnWithout_rotConfig R ω v).mp hinf⟩
    · rintro ⟨w, hw, hinf⟩
      rw [← himg] at hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨v, hv, (infConnWithout_rotConfig R ω v).mpr hinf⟩
  rw [← hpre, measurePreserving_rotConfig.measure_preimage
    (measurableSet_sideArm (boxBonds R) S₁).compl.nullMeasurableSet]

/-! #### Primal 4-fold symmetry on `B_0 R` and `F_z R` (`rotHalfConfig`) -/

private noncomputable def B_0 (R : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Icc (-R + 1) R ×ˢ Finset.Icc (-R + 1) R

private lemma mem_B0_iff (R : ℤ) (p : ℤ × ℤ) :
    p ∈ B_0 R ↔ -R + 1 ≤ p.1 ∧ p.1 ≤ R ∧ -R + 1 ≤ p.2 ∧ p.2 ≤ R := by
  simp [B_0, and_assoc]

private noncomputable def F_z (R : ℤ) : Finset Bond := (boxBonds R).image dualBond

private lemma mem_F_z_iff (R : ℤ) (b : Bond) :
    b ∈ F_z R ↔ bondU b ∈ B_0 R ∨ bondV b ∈ B_0 R := by
  simp only [F_z, Finset.mem_image]
  constructor
  · rintro ⟨e, he, rfl⟩
    have he' := (mem_boxBonds_iff R e).mp he
    rcases e with ⟨(_ | _), u, v⟩ <;>
      simp only [dualBond, Equiv.coe_fn_mk, bondU, bondV, mem_box_iff, mem_B0_iff] at he' ⊢
    · by_cases hv : v = -R
      · right; omega
      · left; omega
    · by_cases hu : u = -R
      · right; omega
      · left; omega
  · intro h
    refine ⟨dualBond.symm b, (mem_boxBonds_iff R _).mpr ?_, dualBond.apply_symm_apply b⟩
    rcases b with ⟨(_ | _), u, v⟩ <;> rcases h with h1 | h1 <;>
      simp only [dualBond, Equiv.coe_fn_symm_mk, bondU, bondV, mem_box_iff, mem_B0_iff] at h1 ⊢ <;>
      constructor <;> omega

private lemma rotHalfBond_mem_F_z (R : ℤ) (b : Bond) : rotHalfBond b ∈ F_z R ↔ b ∈ F_z R := by
  rcases b with ⟨(_ | _), u, v⟩ <;>
    simp only [rotHalfBond, Equiv.coe_fn_mk, mem_F_z_iff, mem_B0_iff, bondU, bondV] <;> omega

private def rotHalfIso (R : ℤ) (ω : Config) :
    graphWithout (rotHalfConfig ω) (F_z R) ≃g graphWithout ω (F_z R) where
  toFun := rotHalfVert
  invFun p := (p.2, 1 - p.1)
  left_inv p := by ext <;> simp [rotHalfVert]
  right_inv p := by ext <;> simp [rotHalfVert]
  map_rel_iff' := by
    rintro ⟨px, py⟩ ⟨qx, qy⟩
    change (graphWithout ω (F_z R)).Adj (rotHalfVert (px, py)) (rotHalfVert (qx, qy)) ↔
      (graphWithout (rotHalfConfig ω) (F_z R)).Adj (px, py) (qx, qy)
    constructor
    · rintro ⟨b, hbF, hb, hbp⟩
      refine ⟨rotHalfBond.symm b, fun h => hbF (by have := (rotHalfBond_mem_F_z R (rotHalfBond.symm b)).mpr h; simpa using this),
        by simpa [rotHalfConfig] using hb, ?_⟩
      rcases b with ⟨(_ | _), u, v⟩ <;> rcases hbp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [bondU, bondV, rotHalfVert, rotHalfBond, Equiv.coe_fn_symm_mk, Prod.mk.injEq] at h1 h2 ⊢
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    · rintro ⟨b, hbF, hb, hbp⟩
      refine ⟨rotHalfBond b, fun h => hbF ((rotHalfBond_mem_F_z R b).mp h), hb, ?_⟩
      rcases b with ⟨(_ | _), u, v⟩ <;> rcases hbp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        simp only [bondU, bondV, rotHalfVert, rotHalfBond, Equiv.coe_fn_mk, Prod.mk.injEq] at h1 h2 ⊢
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · right; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
      · left; exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

private lemma infConnWithout_rotHalfConfig (R : ℤ) (ω : Config) (v : ℤ × ℤ) :
    InfConnWithout (rotHalfConfig ω) (F_z R) v ↔ InfConnWithout ω (F_z R) (rotHalfVert v) := by
  have habs : ∀ t : ℤ, |t| - 1 ≤ |1 - t| := fun t => by
    rcases le_or_gt 0 t with h1 | h1 <;> rcases le_or_gt 0 (1 - t) with h2 | h2
    · rw [abs_of_nonneg h1, abs_of_nonneg h2]; omega
    · rw [abs_of_nonneg h1, abs_of_neg h2]; omega
    · rw [abs_of_neg h1, abs_of_nonneg h2]; omega
    · rw [abs_of_neg h1, abs_of_neg h2]; omega
  let e := rotHalfIso R ω
  constructor
  · intro h n
    obtain ⟨w, hw, ⟨p⟩⟩ := h (n + 1)
    refine ⟨rotHalfVert w, ?_, ⟨p.map e.toHom⟩⟩
    simp only [rotHalfVert]
    rcases hw with hx | hy
    · right; omega
    · left; have := habs w.2; omega
  · intro h n
    obtain ⟨w, hw, ⟨p⟩⟩ := h (n + 1)
    have h1 : e.symm (rotHalfVert v) = v := e.symm_apply_apply v
    refine ⟨e.symm w, ?_, ⟨(p.map e.symm.toHom).copy h1 rfl⟩⟩
    change (n : ℤ) ≤ |w.2| ∨ (n : ℤ) ≤ |1 - w.1|
    rcases hw with hx | hy
    · right; have := habs w.1; omega
    · left; omega

private noncomputable def primalSideL (R : ℤ) : Finset (ℤ × ℤ) := (Finset.Icc (-R + 1) R).image (fun y => (-R, y))
private noncomputable def primalSideB (R : ℤ) : Finset (ℤ × ℤ) := (Finset.Icc (-R + 1) R).image (fun x => (x, -R))
private noncomputable def primalSideR (R : ℤ) : Finset (ℤ × ℤ) := (Finset.Icc (-R + 1) R).image (fun y => (R + 1, y))
private noncomputable def primalSideT (R : ℤ) : Finset (ℤ × ℤ) := (Finset.Icc (-R + 1) R).image (fun x => (x, R + 1))

private lemma P_sideArm_rotHalf (R : ℤ) (S₁ S₂ : Finset (ℤ × ℤ)) (himg : S₁.image rotHalfVert = S₂) :
    P {ω | ∃ v ∈ S₁, InfConnWithout ω (F_z R) v}ᶜ =
    P {ω | ∃ v ∈ S₂, InfConnWithout ω (F_z R) v}ᶜ := by
  have hpre : rotHalfConfig ⁻¹' {ω | ∃ v ∈ S₁, InfConnWithout ω (F_z R) v}ᶜ =
      {ω | ∃ v ∈ S₂, InfConnWithout ω (F_z R) v}ᶜ := by
    ext ω
    simp only [mem_preimage, mem_compl_iff, mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨v, hv, hinf⟩
      exact ⟨rotHalfVert v, himg ▸ Finset.mem_image_of_mem _ hv, (infConnWithout_rotHalfConfig R ω v).mp hinf⟩
    · rintro ⟨w, hw, hinf⟩
      rw [← himg] at hw
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
      exact ⟨v, hv, (infConnWithout_rotHalfConfig R ω v).mpr hinf⟩
  rw [← hpre, measurePreserving_rotHalfConfig.measure_preimage
    (measurableSet_sideArm (F_z R) S₁).compl.nullMeasurableSet]

/-! #### Last-exit lemmas for `box R` (dual) and `B_0 R` (primal) -/

private lemma finset_infConnWithout_of_forall {ω : Config} {F : Finset Bond}
    {S : Finset (ℤ × ℤ)}
    (h : ∀ N : ℕ, ∃ v ∈ S, ∃ z : ℤ × ℤ, ((N : ℤ) ≤ |z.1| ∨ (N : ℤ) ≤ |z.2|) ∧
      (graphWithout ω F).Reachable v z) :
    ∃ v ∈ S, InfConnWithout ω F v := by
  classical
  by_contra hnone; push Not at hnone
  have hbad : ∀ v ∈ S, ∃ n : ℕ, ∀ z : ℤ × ℤ, ((n : ℤ) ≤ |z.1| ∨ (n : ℤ) ≤ |z.2|) →
      ¬ (graphWithout ω F).Reachable v z := by
    intro v hv; have := hnone v hv; unfold InfConnWithout at this; push Not at this; exact this
  let N : ℕ := S.sup fun v => if hv : v ∈ S then (hbad v hv).choose else 0
  obtain ⟨v, hv, z, hzN, hvz⟩ := h N
  have hle : (hbad v hv).choose ≤ N := by
    have h1 := Finset.le_sup (f := fun v => if hv : v ∈ S then (hbad v hv).choose else 0) hv
    rwa [dif_pos hv] at h1
  have hzc : ((hbad v hv).choose : ℤ) ≤ |z.1| ∨ ((hbad v hv).choose : ℤ) ≤ |z.2| := by
    have : ((hbad v hv).choose : ℤ) ≤ (N : ℤ) := by exact_mod_cast hle
    omega
  exact (hbad v hv).choose_spec z hzc hvz

private lemma last_exit_box {ω : Config} {R : ℕ} {u : ℤ × ℤ}
    (hu : u ∈ box R) (hinf : InfConn ω u) :
    ∃ v ∈ boxBdy R, InfConnWithout ω (boxBonds R) v := by
  have hstep_last : ∀ (k : ℕ) {x z : ℤ × ℤ} (w : (primalGraph ω).Walk x z), w.length = k →
      x ∈ box R → z ∉ box R →
      ∃ v ∈ boxBdy R, (graphWithout ω (boxBonds R)).Reachable v z := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x z w hlen hx hz
      cases w with
      | nil => exact absurd hx hz
      | @cons x c z hadj w' =>
        by_cases hc : c ∈ box R
        · exact ih w'.length (by simp [← hlen]) w' rfl hc hz
        · by_cases hret : ∃ y ∈ w'.support, y ∈ box R
          · obtain ⟨y, hy_supp, hy_box⟩ := hret
            let w₂ := w'.dropUntil y hy_supp
            have hlt : w₂.length < k := by
              have hle : w₂.length ≤ w'.length := by
                have hspec := SimpleGraph.Walk.take_spec w' hy_supp
                have := congrArg SimpleGraph.Walk.length hspec
                rw [SimpleGraph.Walk.length_append] at this
                dsimp only [w₂]; omega
              simp only [SimpleGraph.Walk.length_cons] at hlen; omega
            exact ih w₂.length hlt w₂ rfl hy_box hz
          · push Not at hret
            have hx_bdy : x ∈ boxBdy R := by
              have hx' := (mem_box_iff R x).mp hx
              have hstep : (c.1 = x.1 + 1 ∧ c.2 = x.2) ∨ (c.1 = x.1 - 1 ∧ c.2 = x.2) ∨
                  (c.1 = x.1 ∧ c.2 = x.2 + 1) ∨ (c.1 = x.1 ∧ c.2 = x.2 - 1) := by
                obtain ⟨⟨(_ | _), a0, b0⟩, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hadj <;> simp [bondU, bondV]
              rw [mem_box_iff] at hc
              refine Finset.mem_filter.mpr ⟨hx, ?_⟩
              rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; have : x.1 = R := by omega
                rw [this, abs_of_nonneg (by omega)]
              · left; have : x.1 = -R := by omega
                rw [this, abs_neg, abs_of_nonneg (by omega)]
              · right; have : x.2 = R := by omega
                rw [this, abs_of_nonneg (by omega)]
              · right; have : x.2 = -R := by omega
                rw [this, abs_neg, abs_of_nonneg (by omega)]
            have hxc : (graphWithout ω (boxBonds R)).Adj x c := by
              obtain ⟨e, he, hbp⟩ := hadj
              refine ⟨e, fun hm => ?_, he, hbp⟩
              have ⟨hU, hV⟩ := (mem_boxBonds_iff R e).mp hm
              rcases hbp with ⟨_, rfl⟩ | ⟨rfl, _⟩
              · exact hc hV
              · exact hc hU
            have hlift : ∀ {p q : ℤ × ℤ} (t : (primalGraph ω).Walk p q),
                (∀ y ∈ t.support, y ∉ box R) → (graphWithout ω (boxBonds R)).Walk p q := by
              intro p q t
              induction t with
              | nil => intro _; exact .nil
              | @cons p r q h1 t1 ih1 =>
                intro hno
                have hp : p ∉ box R := hno p (by simp)
                have h1' : (graphWithout ω (boxBonds R)).Adj p r := by
                  obtain ⟨e, he, hbp⟩ := h1
                  refine ⟨e, fun hm => ?_, he, hbp⟩
                  have ⟨hU, hV⟩ := (mem_boxBonds_iff R e).mp hm
                  rcases hbp with ⟨rfl, _⟩ | ⟨_, rfl⟩
                  · exact hp hU
                  · exact hp hV
                exact SimpleGraph.Walk.cons h1' (ih1 fun y hy => hno y (by simp [hy]))
            exact ⟨x, hx_bdy, (SimpleGraph.Walk.cons hxc (hlift w' hret)).reachable⟩
  refine finset_infConnWithout_of_forall fun N => ?_
  rw [infConn_iff] at hinf
  obtain ⟨z, hzN, ⟨w⟩⟩ := hinf (max N (R + 1))
  have hz_out : z ∉ box R := by
    rw [mem_box_iff]; intro hz
    have hz1 : |z.1| ≤ R := abs_le.mpr ⟨hz.1, hz.2.1⟩
    have hz2 : |z.2| ≤ R := abs_le.mpr ⟨hz.2.2.1, hz.2.2.2⟩
    have : (R : ℤ) + 1 ≤ ((max N (R + 1) : ℕ) : ℤ) := by exact_mod_cast le_max_right N (R + 1)
    omega
  obtain ⟨v, hv, hvz⟩ := hstep_last w.length w rfl hu hz_out
  have hNle : (N : ℤ) ≤ ((max N (R + 1) : ℕ) : ℤ) := by exact_mod_cast le_max_left N (R + 1)
  exact ⟨v, hv, z, by omega, hvz⟩

private lemma last_exit_B0 {ω : Config} {R : ℕ} {u : ℤ × ℤ}
    (hu : u ∈ B_0 R) (hinf : InfConn ω u) :
    ∃ v ∈ primalSideL R ∪ primalSideB R ∪ primalSideR R ∪ primalSideT R,
      InfConnWithout ω (F_z R) v := by
  let S4 := primalSideL R ∪ primalSideB R ∪ primalSideR R ∪ primalSideT R
  have hstep_last : ∀ (k : ℕ) {x z : ℤ × ℤ} (w : (primalGraph ω).Walk x z), w.length = k →
      x ∈ B_0 R → z ∉ B_0 R →
      ∃ v ∈ S4, (graphWithout ω (F_z R)).Reachable v z := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro x z w hlen hx hz
      cases w with
      | nil => exact absurd hx hz
      | @cons x c z hadj w' =>
        by_cases hc : c ∈ B_0 R
        · exact ih w'.length (by simp [← hlen]) w' rfl hc hz
        · by_cases hret : ∃ y ∈ w'.support, y ∈ B_0 R
          · obtain ⟨y, hy_supp, hy_box⟩ := hret
            let w₂ := w'.dropUntil y hy_supp
            have hlt : w₂.length < k := by
              have hle : w₂.length ≤ w'.length := by
                have hspec := SimpleGraph.Walk.take_spec w' hy_supp
                have := congrArg SimpleGraph.Walk.length hspec
                rw [SimpleGraph.Walk.length_append] at this
                dsimp only [w₂]; omega
              simp only [SimpleGraph.Walk.length_cons] at hlen; omega
            exact ih w₂.length hlt w₂ rfl hy_box hz
          · push Not at hret
            have hc_S4 : c ∈ S4 := by
              have hx' := (mem_B0_iff R x).mp hx
              have hstep : (c.1 = x.1 + 1 ∧ c.2 = x.2) ∨ (c.1 = x.1 - 1 ∧ c.2 = x.2) ∨
                  (c.1 = x.1 ∧ c.2 = x.2 + 1) ∨ (c.1 = x.1 ∧ c.2 = x.2 - 1) := by
                obtain ⟨⟨(_ | _), a0, b0⟩, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hadj <;> simp [bondU, bondV]
              rw [mem_B0_iff] at hc
              simp only [S4, primalSideL, primalSideB, primalSideR, primalSideT,
                Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
              rcases hstep with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · left; right; exact ⟨c.2, ⟨by omega, by omega⟩, Prod.ext (by omega) rfl⟩
              · left; left; left; exact ⟨c.2, ⟨by omega, by omega⟩, Prod.ext (by omega) rfl⟩
              · right; exact ⟨c.1, ⟨by omega, by omega⟩, Prod.ext rfl (by omega)⟩
              · left; left; right; exact ⟨c.1, ⟨by omega, by omega⟩, Prod.ext rfl (by omega)⟩
            have hlift : ∀ {p q : ℤ × ℤ} (t : (primalGraph ω).Walk p q),
                (∀ y ∈ t.support, y ∉ B_0 R) → (graphWithout ω (F_z R)).Walk p q := by
              intro p q t
              induction t with
              | nil => intro _; exact .nil
              | @cons p r q h1 t1 ih1 =>
                intro hno
                have hp : p ∉ B_0 R := hno p (by simp)
                have hr : r ∉ B_0 R := hno r (by simp)
                have h1' : (graphWithout ω (F_z R)).Adj p r := by
                  obtain ⟨e, he, hbp⟩ := h1
                  refine ⟨e, fun hm => ?_, he, hbp⟩
                  rcases (mem_F_z_iff R e).mp hm with hU | hV
                  · rcases hbp with ⟨rfl, _⟩ | ⟨rfl, _⟩
                    · exact hp hU
                    · exact hr hU
                  · rcases hbp with ⟨_, rfl⟩ | ⟨_, rfl⟩
                    · exact hr hV
                    · exact hp hV
                exact SimpleGraph.Walk.cons h1' (ih1 fun y hy => hno y (by simp [hy]))
            exact ⟨c, hc_S4, (hlift w' hret).reachable⟩
  refine finset_infConnWithout_of_forall fun N => ?_
  rw [infConn_iff] at hinf
  obtain ⟨z, hzN, ⟨w⟩⟩ := hinf (max N (R + 1))
  have hz_out : z ∉ B_0 R := by
    rw [mem_B0_iff]; intro hz
    have hz1 : |z.1| ≤ R := abs_le.mpr ⟨by omega, hz.2.1⟩
    have hz2 : |z.2| ≤ R := abs_le.mpr ⟨by omega, hz.2.2.2⟩
    have : (R : ℤ) + 1 ≤ ((max N (R + 1) : ℕ) : ℤ) := by exact_mod_cast le_max_right N (R + 1)
    omega
  obtain ⟨v, hv, hvz⟩ := hstep_last w.length w rfl hu hz_out
  have hNle : (N : ℤ) ≤ ((max N (R + 1) : ℕ) : ℤ) := by exact_mod_cast le_max_left N (R + 1)
  exact ⟨v, hv, z, by omega, hvz⟩

/-! #### Explicit Zhang Crossing Chains `H_bonds` & Dual Spine `Q_in` -/

private def degAt (S : Finset Bond) (p : ℤ × ℤ) : ZMod 2 :=
  bondInd S (false, (p.1, p.2)) + bondInd S (false, (p.1 - 1, p.2)) +
  bondInd S (true, (p.1, p.2)) + bondInd S (true, (p.1, p.2 - 1))

private lemma degAt_union_disjoint {S T : Finset Bond} (h : Disjoint S T) (p : ℤ × ℤ) :
    degAt (S ∪ T) p = degAt S p + degAt T p := by
  have hbi : ∀ b : Bond, bondInd (S ∪ T) b = bondInd S b + bondInd T b := by
    intro b; by_cases hs : b ∈ S <;> by_cases ht : b ∈ T
    · exact absurd ht (Finset.disjoint_left.mp h hs)
    · simp [bondInd, hs, ht]
    · simp [bondInd, hs, ht]
    · simp [bondInd, hs, ht]
  unfold degAt; simp_rw [hbi]; ring

private noncomputable def hSeg (x₁ x₂ y : ℤ) : Finset Bond :=
  (Finset.Ico (min x₁ x₂) (max x₁ x₂)).image (fun x => (false, (x, y)))

private noncomputable def vSeg (x y₁ y₂ : ℤ) : Finset Bond :=
  (Finset.Ico (min y₁ y₂) (max y₁ y₂)).image (fun y => (true, (x, y)))

private lemma mem_hSeg_iff (x₁ x₂ y : ℤ) (b : Bond) :
    b ∈ hSeg x₁ x₂ y ↔ b.1 = false ∧ b.2.2 = y ∧ min x₁ x₂ ≤ b.2.1 ∧ b.2.1 < max x₁ x₂ := by
  rcases b with ⟨(_ | _), u, v⟩ <;> simp only [hSeg, Finset.mem_image, Finset.mem_Ico,
    Prod.mk.injEq, reduceCtorEq, false_and, true_and]
  · constructor
    · rintro ⟨a, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨rfl, h1, h2⟩
    · rintro ⟨rfl, h1, h2⟩; exact ⟨u, ⟨h1, h2⟩, rfl, rfl⟩
  · exact ⟨fun ⟨_, _, h⟩ => h.elim, False.elim⟩

private lemma mem_vSeg_iff (x y₁ y₂ : ℤ) (b : Bond) :
    b ∈ vSeg x y₁ y₂ ↔ b.1 = true ∧ b.2.1 = x ∧ min y₁ y₂ ≤ b.2.2 ∧ b.2.2 < max y₁ y₂ := by
  rcases b with ⟨(_ | _), u, v⟩ <;> simp only [vSeg, Finset.mem_image, Finset.mem_Ico,
    Prod.mk.injEq, reduceCtorEq, false_and, true_and]
  · exact ⟨fun ⟨_, _, h⟩ => h.elim, False.elim⟩
  · constructor
    · rintro ⟨a, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨rfl, h1, h2⟩
    · rintro ⟨rfl, h1, h2⟩; exact ⟨v, ⟨h1, h2⟩, rfl, rfl⟩

private lemma degAt_hSeg (x₁ x₂ y : ℤ) (p : ℤ × ℤ) :
    degAt (hSeg x₁ x₂ y) p = (if p = (x₁, y) then (1 : ZMod 2) else 0) +
      (if p = (x₂, y) then 1 else 0) := by
  rcases p with ⟨u, v⟩
  simp only [degAt, bondInd, mem_hSeg_iff, Bool.true_eq_false, false_and, ↓reduceIte, add_zero,
    true_and, Prod.mk.injEq]
  by_cases hvy : v = y
  · subst hvy; simp only [and_true, true_and]
    rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]; split_ifs <;> first | omega | decide
    · rw [min_self, max_self]; split_ifs <;> first | omega | decide
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]; split_ifs <;> first | omega | decide
  · simp [hvy]

private lemma degAt_vSeg (x y₁ y₂ : ℤ) (p : ℤ × ℤ) :
    degAt (vSeg x y₁ y₂) p = (if p = (x, y₁) then (1 : ZMod 2) else 0) +
      (if p = (x, y₂) then 1 else 0) := by
  rcases p with ⟨u, v⟩
  simp only [degAt, bondInd, mem_vSeg_iff, Bool.false_eq_true, false_and, ↓reduceIte, zero_add,
    true_and, Prod.mk.injEq]
  by_cases hux : u = x
  · subst hux; simp only [true_and]
    rcases lt_trichotomy y₁ y₂ with hlt | rfl | hgt
    · rw [min_eq_left hlt.le, max_eq_right hlt.le]; split_ifs <;> first | omega | decide
    · rw [min_self, max_self]; split_ifs <;> first | omega | decide
    · rw [min_eq_right hgt.le, max_eq_left hgt.le]; split_ifs <;> first | omega | decide
  · simp [hux]

private noncomputable def H_bonds (R yL yR : ℤ) : Finset Bond :=
  hSeg (-R) (-R + 1) yL ∪ vSeg (-R + 1) yL 0 ∪ hSeg (-R + 1) R 0 ∪ vSeg R 0 yR ∪ hSeg R (R + 1) yR

private lemma degAt_H_bonds {R yL yR : ℤ} (hR : 2 ≤ R) (p : ℤ × ℤ) :
    degAt (H_bonds R yL yR) p =
      (if p = (-R, yL) then (1 : ZMod 2) else 0) + (if p = (R + 1, yR) then 1 else 0) := by
  unfold H_bonds
  have hd1 : Disjoint (hSeg (-R) (-R + 1) yL) (vSeg (-R + 1) yL 0) := by
    rw [Finset.disjoint_left]; intro b h1 h2
    rw [mem_hSeg_iff] at h1; rw [mem_vSeg_iff] at h2; simp_all
  have hd2 : Disjoint (hSeg (-R) (-R + 1) yL ∪ vSeg (-R + 1) yL 0) (hSeg (-R + 1) R 0) := by
    rw [Finset.disjoint_left]; intro b h1 h2
    rw [mem_hSeg_iff] at h2
    rcases Finset.mem_union.mp h1 with ha | hb
    · rw [mem_hSeg_iff] at ha; omega
    · rw [mem_vSeg_iff] at hb; simp_all
  have hd3 : Disjoint (hSeg (-R) (-R + 1) yL ∪ vSeg (-R + 1) yL 0 ∪ hSeg (-R + 1) R 0) (vSeg R 0 yR) := by
    rw [Finset.disjoint_left]; intro b h1 h2
    rw [mem_vSeg_iff] at h2
    rcases Finset.mem_union.mp h1 with h12 | hc
    · rcases Finset.mem_union.mp h12 with ha | hb
      · rw [mem_hSeg_iff] at ha; simp_all
      · rw [mem_vSeg_iff] at hb; omega
    · rw [mem_hSeg_iff] at hc; simp_all
  have hd4 : Disjoint (hSeg (-R) (-R + 1) yL ∪ vSeg (-R + 1) yL 0 ∪ hSeg (-R + 1) R 0 ∪ vSeg R 0 yR)
      (hSeg R (R + 1) yR) := by
    rw [Finset.disjoint_left]; intro b h1 h2
    rw [mem_hSeg_iff] at h2
    rcases Finset.mem_union.mp h1 with h123 | hd
    · rcases Finset.mem_union.mp h123 with h12 | hc
      · rcases Finset.mem_union.mp h12 with ha | hb
        · rw [mem_hSeg_iff] at ha; omega
        · rw [mem_vSeg_iff] at hb; simp_all
      · rw [mem_hSeg_iff] at hc; omega
    · rw [mem_vSeg_iff] at hd; simp_all
  rw [degAt_union_disjoint hd4, degAt_union_disjoint hd3, degAt_union_disjoint hd2,
    degAt_union_disjoint hd1, degAt_hSeg, degAt_vSeg, degAt_hSeg, degAt_vSeg, degAt_hSeg]
  exact (by decide : ∀ a b c d e f : ZMod 2, (a + b) + (b + c) + (c + d) + (d + e) + (e + f) = a + f)
    _ _ _ _ _ _

private lemma H_bonds_subset_F_z {R yL yR : ℤ} (hR : 2 ≤ R)
    (hyL : -R + 1 ≤ yL ∧ yL ≤ R) (hyR : -R + 1 ≤ yR ∧ yR ≤ R) :
    H_bonds R yL yR ⊆ F_z R := by
  intro b hb
  rw [mem_F_z_iff]
  simp only [H_bonds, Finset.mem_union, mem_hSeg_iff, mem_vSeg_iff] at hb
  rcases b with ⟨(_ | _), u, v⟩ <;> simp only [bondU, bondV, mem_B0_iff] <;> dsimp only at hb
  · rcases hb with (((h1 | h2) | h3) | h4) | h5
    · right; omega
    · exact absurd h2.1 (by decide)
    · left; omega
    · exact absurd h4.1 (by decide)
    · left; omega
  · rcases hb with (((h1 | h2) | h3) | h4) | h5
    · exact absurd h1.1 (by decide)
    · left; omega
    · exact absurd h3.1 (by decide)
    · left; omega
    · exact absurd h5.1 (by decide)

private lemma H_bonds_crossing_props {R yL yR : ℤ} (hR : 2 ≤ R)
    (hyL : -R + 1 ≤ yL ∧ yL ≤ R) (hyR : -R + 1 ≤ yR ∧ yR ≤ R) :
    (false, (0, 0)) ∈ H_bonds R yL yR ∧
    (∀ k : ℤ, k ≠ 0 → (false, (0, k)) ∉ H_bonds R yL yR) ∧
    (∀ x : ℤ, (true, (x, R)) ∉ H_bonds R yL yR) ∧
    (∀ x : ℤ, (true, (x, -R)) ∉ H_bonds R yL yR) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [H_bonds, Finset.mem_union, mem_hSeg_iff]
    left; left; right; exact ⟨trivial, trivial, by omega, by omega⟩
  · intro k hk hm
    simp only [H_bonds, Finset.mem_union, mem_hSeg_iff, mem_vSeg_iff] at hm
    rcases hm with (((h1 | h2) | h3) | h4) | h5 <;> simp_all <;> omega
  · intro x hm
    simp only [H_bonds, Finset.mem_union, mem_hSeg_iff, mem_vSeg_iff] at hm
    rcases hm with (((h1 | h2) | h3) | h4) | h5 <;> simp_all <;> omega
  · intro x hm
    simp only [H_bonds, Finset.mem_union, mem_hSeg_iff, mem_vSeg_iff] at hm
    rcases hm with (((h1 | h2) | h3) | h4) | h5 <;> simp_all <;> omega

private lemma primalPath_bondSet {ω : Config} {a b : ℤ × ℤ} (p : (primalGraph ω).Walk a b) (hp : p.edges.Nodup) :
    ∃ S : Finset Bond, (∀ e ∈ S, ω e = true) ∧
      ∀ q : ℤ × ℤ, degAt S q = (if q = a then (1 : ZMod 2) else 0) + (if q = b then 1 else 0) := by
  classical
  let M : ℕ := p.support.toFinset.sup (fun q : ℤ × ℤ => max q.1.natAbs q.2.natAbs)
  have hlift : ∀ {u v : ℤ × ℤ} (t : (primalGraph ω).Walk u v),
      (∀ z ∈ t.support, z ∈ box M) →
      ∃ w : (chainGraph (boxBonds M)).Walk u v, w.edges = t.edges ∧ ∀ e ∈ walkBonds w, ω e = true := by
    intro u v t
    induction t with
    | nil => intro _; exact ⟨.nil, rfl, fun e he => by simp [walkBonds] at he⟩
    | @cons u r v hadj t' ih =>
      intro hmem
      have hu : u ∈ box M := hmem u (by simp)
      have hr : r ∈ box M := hmem r (by simp)
      have hadj_ex : ∃ e : Bond, ω e = true ∧ ((bondU e = u ∧ bondV e = r) ∨ (bondU e = r ∧ bondV e = u)) := hadj
      obtain ⟨e, he, hbp⟩ := hadj_ex
      have heM : e ∈ boxBonds M := (mem_boxBonds_iff M e).mpr (by
        rcases hbp with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact ⟨h1.symm ▸ hu, h2.symm ▸ hr⟩
        · exact ⟨h1.symm ▸ hr, h2.symm ▸ hu⟩)
      have hadj' : (chainGraph (boxBonds M)).Adj u r := ⟨e, heM, hbp⟩
      obtain ⟨w', hw'e, hw'o⟩ := ih (fun z hz => hmem z (by simp [hz]))
      refine ⟨SimpleGraph.Walk.cons hadj' w', by simp [hw'e], fun b0 hb0 => ?_⟩
      simp only [walkBonds, Finset.mem_insert] at hb0
      rcases hb0 with rfl | hb1
      · rwa [edgeBond_eq_of_endpoints hbp]
      · exact hw'o b0 hb1
  obtain ⟨w, hwe, hwo⟩ := hlift p fun z hz => by
    have h1 : max z.1.natAbs z.2.natAbs ≤ M :=
      Finset.le_sup (f := fun q : ℤ × ℤ => max q.1.natAbs q.2.natAbs) (List.mem_toFinset.mpr hz)
    have hx : |z.1| = (z.1.natAbs : ℤ) := Int.abs_eq_natAbs _
    have hy : |z.2| = (z.2.natAbs : ℤ) := Int.abs_eq_natAbs _
    rw [mem_box_iff]; omega
  refine ⟨walkBonds w, hwo, fun ⟨u, v⟩ => ?_⟩
  exact walkBonds_boundary w (hwe ▸ hp) u v

private lemma exists_horizGridWalk (y : ℤ) :
    ∀ (k : ℕ) (x₁ x₂ : ℤ), (x₂ - x₁).natAbs = k →
      ∃ w : gridGraph.Walk (x₁, y) (x₂, y),
        ∀ d ∈ w.darts, ∃ u : ℤ, min x₁ x₂ ≤ u ∧ u < max x₁ x₂ ∧ edgeBond d.fst d.snd = (false, (u, y)) := by
  intro k
  induction k with
  | zero =>
    intro x₁ x₂ hk; have : x₁ = x₂ := by omega
    subst this; exact ⟨.nil, fun d hd => by simp at hd⟩
  | succ k ih =>
    intro x₁ x₂ hk
    by_cases hlt : x₁ < x₂
    · have hadj : gridGraph.Adj (x₁, y) (x₁ + 1, y) := ⟨(false, (x₁, y)), Or.inl ⟨rfl, rfl⟩⟩
      obtain ⟨w', hw'⟩ := ih (x₁ + 1) x₂ (by omega)
      refine ⟨SimpleGraph.Walk.cons hadj w', fun d hd => ?_⟩
      simp only [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
      rcases hd with rfl | hd'
      · exact ⟨x₁, by omega, by omega, edgeBond_eq_of_endpoints (Or.inl ⟨rfl, rfl⟩)⟩
      · obtain ⟨u, hu1, hu2, hue⟩ := hw' d hd'; exact ⟨u, by omega, by omega, hue⟩
    · have hadj : gridGraph.Adj (x₁, y) (x₁ - 1, y) := ⟨(false, (x₁ - 1, y)), Or.inr ⟨rfl, by simp [bondV]⟩⟩
      obtain ⟨w', hw'⟩ := ih (x₁ - 1) x₂ (by omega)
      refine ⟨SimpleGraph.Walk.cons hadj w', fun d hd => ?_⟩
      simp only [SimpleGraph.Walk.darts_cons, List.mem_cons] at hd
      rcases hd with rfl | hd'
      · exact ⟨x₁ - 1, by omega, by omega, edgeBond_eq_of_endpoints (Or.inr ⟨rfl, by simp [bondV]⟩)⟩
      · obtain ⟨u, hu1, hu2, hue⟩ := hw' d hd'; exact ⟨u, by omega, by omega, hue⟩

private lemma exists_vertGridWalkDown (x : ℤ) (S : Finset Bond) :
    ∀ (k : ℕ) (y₂ : ℤ),
      ∃ w : gridGraph.Walk (x, y₂ + k) (x, y₂),
        walkCrossings S w = ∑ m ∈ Finset.Ioc y₂ (y₂ + k), bondInd S (false, (x, m)) := by
  intro k
  induction k with
  | zero =>
    intro y₂
    exact ⟨(.nil : gridGraph.Walk (x, y₂) (x, y₂)).copy (by simp) rfl, by
      rw [walkCrossings_copy]; simp [walkCrossings]⟩
  | succ k ih =>
    intro y₂
    have hadj : gridGraph.Adj (x, y₂ + ((k + 1 : ℕ) : ℤ)) (x, y₂ + (k : ℤ)) :=
      ⟨(true, (x, y₂ + (k : ℤ))), Or.inr ⟨rfl, Prod.ext rfl (by dsimp only [bondV]; omega)⟩⟩
    obtain ⟨w', hw'⟩ := ih y₂
    refine ⟨SimpleGraph.Walk.cons hadj w', ?_⟩
    simp only [walkCrossings, hw']
    have heb : edgeBond (x, y₂ + ((k + 1 : ℕ) : ℤ)) (x, y₂ + (k : ℤ)) = (true, (x, y₂ + (k : ℤ))) :=
      edgeBond_eq_of_endpoints (Or.inr ⟨rfl, Prod.ext rfl (by dsimp only [bondV]; omega)⟩)
    rw [heb]
    have hdb : dualBond (true, (x, y₂ + (k : ℤ))) = (false, (x, y₂ + ((k + 1 : ℕ) : ℤ))) := by
      simp only [dualBond, Equiv.coe_fn_mk, Prod.mk.injEq, true_and]; omega
    rw [hdb]
    have hI : Finset.Ioc y₂ (y₂ + ((k + 1 : ℕ) : ℤ)) =
        insert (y₂ + ((k + 1 : ℕ) : ℤ)) (Finset.Ioc y₂ (y₂ + (k : ℤ))) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
    rw [hI, Finset.sum_insert (by simp)]

private theorem zhang_no_infinite_cluster : P {ω | HasAtLeastKInfClusters 1 ω} = 0 := by
  rcases ergodic_hasAtLeastKInfClusters 1 with h0 | h1
  · exact h0
  · exfalso
    -- Step 1: Choose R ≥ 2 large enough that both B_0 R and box R hit an infinite cluster with prob > 1 - (1/4)^4!
    let Hit (R : ℕ) : Set Config := {ω | ∃ u ∈ B_0 R, InfConn ω u}
    have hHit_mono : Monotone Hit := by
      intro m n hmn ω ⟨u, hu, hinf⟩
      exact ⟨u, (mem_B0_iff n u).mpr (by have := (mem_B0_iff m u).mp hu; omega), hinf⟩
    have hHit_union : (⋃ R : ℕ, Hit R) = {ω | HasAtLeastKInfClusters 1 ω} := by
      ext ω; simp only [mem_iUnion, Hit, mem_ofPred_eq, HasAtLeastKInfClusters]
      constructor
      · rintro ⟨R, u, _, hinf⟩
        exact ⟨fun _ => u, fun _ => hinf, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
      · rintro ⟨f, hf, _⟩
        let u := f 0
        let R : ℕ := max u.1.natAbs u.2.natAbs + 1
        refine ⟨R, u, ?_, hf 0⟩
        have h1 : |u.1| = (u.1.natAbs : ℤ) := Int.abs_eq_natAbs _
        have h2 : |u.2| = (u.2.natAbs : ℤ) := Int.abs_eq_natAbs _
        rw [mem_B0_iff]; dsimp only [R]; omega
    have htend : Tendsto (fun R => P (Hit R)) atTop (nhds 1) := by
      have h := tendsto_measure_iUnion_atTop (μ := P) hHit_mono
      rwa [hHit_union, h1] at h
    have hthresh : (1 : ℝ≥0∞) - ((4 : ℝ≥0∞)⁻¹) ^ 4 < 1 := by
      have hpos : (0 : ℝ≥0∞) < ((4 : ℝ≥0∞)⁻¹) ^ 4 := pos_iff_ne_zero.mpr (pow_ne_zero 4 (by simp))
      exact ENNReal.sub_lt_self (by simp) (by simp) hpos.ne'
    obtain ⟨R₀, hR₀⟩ := (htend.eventually (eventually_gt_nhds hthresh)).exists
    let R : ℕ := max 2 R₀
    have hR2 : 2 ≤ R := le_max_left 2 R₀
    have hR_prob : (1 : ℝ≥0∞) - ((4 : ℝ≥0∞)⁻¹) ^ 4 < P (Hit R) :=
      lt_of_lt_of_le hR₀ (measure_mono (hHit_mono (le_max_right 2 R₀)))
    have hHit_meas : MeasurableSet (Hit R) := by
      have : Hit R = ⋃ u ∈ B_0 R, {ω | InfConn ω u} := by ext ω; simp [Hit]
      rw [this]; exact MeasurableSet.biUnion (B_0 R).countable_toSet fun u _ => measurableSet_infConn u
    have hHit_compl : P (Hit R)ᶜ < ((4 : ℝ≥0∞)⁻¹) ^ 4 := by
      rw [measure_compl hHit_meas (measure_ne_top P _), measure_univ]
      have hle1 : P (Hit R) ≤ 1 := prob_le_one
      have h4le : ((4 : ℝ≥0∞)⁻¹) ^ 4 ≤ 1 := by
        calc ((4 : ℝ≥0∞)⁻¹) ^ 4 ≤ (1 : ℝ≥0∞) ^ 4 := by gcongr; norm_num
          _ = 1 := one_pow 4
      have hr := ENNReal.toReal_strict_mono (by simp) hR_prob
      rw [ENNReal.toReal_sub_of_le h4le (by simp)] at hr
      have hr' : (1 - P (Hit R)).toReal < (((4 : ℝ≥0∞)⁻¹) ^ 4).toReal := by
        rw [ENNReal.toReal_sub_of_le hle1 (by simp)]; linarith
      exact (ENNReal.toReal_lt_toReal (by simp) (ENNReal.pow_ne_top (by simp))).mp hr'
    -- Step 2: 4-way FKG on primal sides of B_P(R) and on dual sides of B_D(R)!
    let AL : Set Config := {ω | ∃ v ∈ primalSideL R, InfConnWithout ω (F_z R) v}
    let AB : Set Config := {ω | ∃ v ∈ primalSideB R, InfConnWithout ω (F_z R) v}
    let AR : Set Config := {ω | ∃ v ∈ primalSideR R, InfConnWithout ω (F_z R) v}
    let AT : Set Config := {ω | ∃ v ∈ primalSideT R, InfConnWithout ω (F_z R) v}
    have hAL_AB : P ALᶜ = P ABᶜ := P_sideArm_rotHalf R (primalSideL R) (primalSideB R) (by
      ext ⟨x, y⟩; simp only [primalSideL, primalSideB, rotHalfVert, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨_, ⟨y0, ⟨h1, h2⟩, rfl⟩, h3⟩
        refine ⟨1 - y0, ⟨by omega, by omega⟩, ?_⟩; simpa using h3
      · rintro ⟨x0, ⟨h1, h2⟩, h3⟩
        refine ⟨(-R, 1 - x0), ⟨1 - x0, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
        ext <;> simp_all <;> omega)
    have hAB_AR : P ABᶜ = P ARᶜ := P_sideArm_rotHalf R (primalSideB R) (primalSideR R) (by
      ext ⟨x, y⟩; simp only [primalSideB, primalSideR, rotHalfVert, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨_, ⟨x0, ⟨h1, h2⟩, rfl⟩, h3⟩
        refine ⟨x0, ⟨h1, h2⟩, ?_⟩; ext <;> simp_all <;> omega
      · rintro ⟨y0, ⟨h1, h2⟩, h3⟩
        refine ⟨(y0, -R), ⟨y0, ⟨h1, h2⟩, rfl⟩, ?_⟩; ext <;> simp_all <;> omega)
    have hAR_AT : P ARᶜ = P ATᶜ := P_sideArm_rotHalf R (primalSideR R) (primalSideT R) (by
      ext ⟨x, y⟩; simp only [primalSideR, primalSideT, rotHalfVert, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨_, ⟨y0, ⟨h1, h2⟩, rfl⟩, h3⟩
        refine ⟨1 - y0, ⟨by omega, by omega⟩, ?_⟩; ext <;> simp_all <;> omega
      · rintro ⟨x0, ⟨h1, h2⟩, h3⟩
        refine ⟨(R + 1, 1 - x0), ⟨1 - x0, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
        ext <;> simp_all <;> omega)
    have hHit_sub_A : Hit R ⊆ AL ∪ AB ∪ AR ∪ AT := by
      rintro ω ⟨u, hu, hinf⟩
      obtain ⟨v, hv, hvinf⟩ := last_exit_B0 hu hinf
      simp only [Finset.mem_union] at hv
      rcases hv with ((hL | hB) | hR') | hT
      · left; left; left; exact ⟨v, hL, hvinf⟩
      · left; left; right; exact ⟨v, hB, hvinf⟩
      · left; right; exact ⟨v, hR', hvinf⟩
      · right; exact ⟨v, hT, hvinf⟩
    have hAL_lt : P ALᶜ < (4 : ℝ≥0∞)⁻¹ := by
      have hpow : (P ALᶜ) ^ 4 < ((4 : ℝ≥0∞)⁻¹) ^ 4 :=
        lt_of_le_of_lt
          ((fkg_four_way (isDecUnion_sideArm_compl _ _) (isDecUnion_sideArm_compl _ _)
            (isDecUnion_sideArm_compl _ _) (isDecUnion_sideArm_compl _ _)
            hAL_AB (hAL_AB.trans hAB_AR) ((hAL_AB.trans hAB_AR).trans hAR_AT)).trans
            (measure_mono (compl_subset_compl.mpr hHit_sub_A))) hHit_compl
      by_contra hge; push Not at hge
      have : ((4 : ℝ≥0∞)⁻¹) ^ 4 ≤ (P ALᶜ) ^ 4 := pow_le_pow_left' hge 4
      exact not_lt_of_ge this hpow
    have hAR_lt : P ARᶜ < (4 : ℝ≥0∞)⁻¹ := by rwa [← hAB_AR, ← hAL_AB]
    let DT0 : Set Config := {ω | ∃ v ∈ dualSideT R, InfConnWithout ω (boxBonds R) v}
    let DL0 : Set Config := {ω | ∃ v ∈ dualSideL R, InfConnWithout ω (boxBonds R) v}
    let DB0 : Set Config := {ω | ∃ v ∈ dualSideB R, InfConnWithout ω (boxBonds R) v}
    let DR0 : Set Config := {ω | ∃ v ∈ dualSideR R, InfConnWithout ω (boxBonds R) v}
    have hDT_DL : P DT0ᶜ = P DL0ᶜ := P_sideArm_rot R (dualSideT R) (dualSideL R) (by
      ext ⟨x, y⟩; simp only [dualSideT, dualSideL, rotVert, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨_, ⟨x0, ⟨h1, h2⟩, rfl⟩, h3⟩; exact ⟨x0, ⟨h1, h2⟩, h3⟩
      · rintro ⟨y0, ⟨h1, h2⟩, h3⟩; exact ⟨(y0, R), ⟨y0, ⟨h1, h2⟩, rfl⟩, h3⟩)
    have hDL_DB : P DL0ᶜ = P DB0ᶜ := P_sideArm_rot R (dualSideL R) (dualSideB R) (by
      ext ⟨x, y⟩; simp only [dualSideL, dualSideB, rotVert, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨_, ⟨y0, ⟨h1, h2⟩, rfl⟩, h3⟩
        refine ⟨-y0, ⟨by omega, by omega⟩, ?_⟩; simpa using h3
      · rintro ⟨x0, ⟨h1, h2⟩, h3⟩
        refine ⟨(-R, -x0), ⟨-x0, ⟨by omega, by omega⟩, rfl⟩, ?_⟩; ext <;> simp_all <;> omega)
    have hDB_DR : P DB0ᶜ = P DR0ᶜ := P_sideArm_rot R (dualSideB R) (dualSideR R) (by
      ext ⟨x, y⟩; simp only [dualSideB, dualSideR, rotVert, Finset.mem_image, Finset.mem_Icc]
      constructor
      · rintro ⟨_, ⟨x0, ⟨h1, h2⟩, rfl⟩, h3⟩
        refine ⟨x0, ⟨h1, h2⟩, ?_⟩; ext <;> simp_all <;> omega
      · rintro ⟨y0, ⟨h1, h2⟩, h3⟩
        refine ⟨(y0, -R), ⟨y0, ⟨h1, h2⟩, rfl⟩, ?_⟩; ext <;> simp_all <;> omega)
    have hHit_sub_D : Hit R ⊆ DT0 ∪ DL0 ∪ DB0 ∪ DR0 := by
      rintro ω ⟨u, hu, hinf⟩
      have hu_box : u ∈ box R := by
        have := (mem_B0_iff R u).mp hu; rw [mem_box_iff]; omega
      obtain ⟨v, hv, hvinf⟩ := last_exit_box hu_box hinf
      simp only [boxBdy, Finset.mem_filter, mem_box_iff] at hv
      rcases hv with ⟨⟨h1, h2, h3, h4⟩, hside⟩
      rcases hside with hx | hy
      · rcases eq_or_eq_neg_of_abs_eq hx with hx1 | hx2
        · right; exact ⟨v, Finset.mem_image.mpr ⟨v.2, Finset.mem_Icc.mpr ⟨h3, h4⟩, Prod.ext hx1.symm rfl⟩, hvinf⟩
        · left; left; right; exact ⟨v, Finset.mem_image.mpr ⟨v.2, Finset.mem_Icc.mpr ⟨h3, h4⟩, Prod.ext hx2.symm rfl⟩, hvinf⟩
      · rcases eq_or_eq_neg_of_abs_eq hy with hy1 | hy2
        · left; left; left; exact ⟨v, Finset.mem_image.mpr ⟨v.1, Finset.mem_Icc.mpr ⟨h1, h2⟩, Prod.ext rfl hy1.symm⟩, hvinf⟩
        · left; right; exact ⟨v, Finset.mem_image.mpr ⟨v.1, Finset.mem_Icc.mpr ⟨h1, h2⟩, Prod.ext rfl hy2.symm⟩, hvinf⟩
    have hDT0_lt : P DT0ᶜ < (4 : ℝ≥0∞)⁻¹ := by
      have hpow : (P DT0ᶜ) ^ 4 < ((4 : ℝ≥0∞)⁻¹) ^ 4 :=
        lt_of_le_of_lt
          ((fkg_four_way (isDecUnion_sideArm_compl _ _) (isDecUnion_sideArm_compl _ _)
            (isDecUnion_sideArm_compl _ _) (isDecUnion_sideArm_compl _ _)
            hDT_DL (hDT_DL.trans hDL_DB) ((hDT_DL.trans hDL_DB).trans hDB_DR)).trans
            (measure_mono (compl_subset_compl.mpr hHit_sub_D))) hHit_compl
      by_contra hge; push Not at hge
      have : ((4 : ℝ≥0∞)⁻¹) ^ 4 ≤ (P DT0ᶜ) ^ 4 := pow_le_pow_left' hge 4
      exact not_lt_of_ge this hpow
    have hDB0_lt : P DB0ᶜ < (4 : ℝ≥0∞)⁻¹ := by rwa [← hDL_DB, ← hDT_DL]
    let DT : Set Config := dualConfig ⁻¹' DT0
    let DB : Set Config := dualConfig ⁻¹' DB0
    have hDT_lt : P DTᶜ < (4 : ℝ≥0∞)⁻¹ := by
      have : DTᶜ = dualConfig ⁻¹' DT0ᶜ := rfl
      rw [this, measurePreserving_dualConfig.measure_preimage
        (measurableSet_sideArm (boxBonds R) (dualSideT R)).compl.nullMeasurableSet]
      exact hDT0_lt
    have hDB_lt : P DBᶜ < (4 : ℝ≥0∞)⁻¹ := by
      have : DBᶜ = dualConfig ⁻¹' DB0ᶜ := rfl
      rw [this, measurePreserving_dualConfig.measure_preimage
        (measurableSet_sideArm (boxBonds R) (dualSideB R)).compl.nullMeasurableSet]
      exact hDB0_lt
    -- Step 3: All 4 arms simultaneously have positive probability!
    let FourArm : Set Config := AL ∩ AR ∩ DT ∩ DB
    have hFour_meas : MeasurableSet FourArm :=
      (((measurableSet_sideArm _ _).inter (measurableSet_sideArm _ _)).inter
        (measurePreserving_dualConfig.measurable (measurableSet_sideArm _ _))).inter
        (measurePreserving_dualConfig.measurable (measurableSet_sideArm _ _))
    have hFour_pos : 0 < P FourArm := by
      have hcompl_lt : P FourArmᶜ < 1 := by
        have hsub : FourArmᶜ ⊆ ALᶜ ∪ ARᶜ ∪ DTᶜ ∪ DBᶜ := by
          intro ω hω; simp only [FourArm, mem_compl_iff, mem_inter_iff, mem_union] at hω ⊢; tauto
        calc P FourArmᶜ
            ≤ P (ALᶜ ∪ ARᶜ ∪ DTᶜ ∪ DBᶜ) := measure_mono hsub
          _ ≤ P ALᶜ + P ARᶜ + P DTᶜ + P DBᶜ := by
              calc P (ALᶜ ∪ ARᶜ ∪ DTᶜ ∪ DBᶜ)
                  ≤ P (ALᶜ ∪ ARᶜ ∪ DTᶜ) + P DBᶜ := measure_union_le _ _
                _ ≤ (P (ALᶜ ∪ ARᶜ) + P DTᶜ) + P DBᶜ := add_le_add (measure_union_le _ _) le_rfl
                _ ≤ ((P ALᶜ + P ARᶜ) + P DTᶜ) + P DBᶜ :=
                    add_le_add (add_le_add (measure_union_le _ _) le_rfl) le_rfl
          _ < (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ := by
              have h1 := ENNReal.add_lt_add hAL_lt hAR_lt
              have h2 := ENNReal.add_lt_add hDT_lt hDB_lt
              simpa [add_assoc] using ENNReal.add_lt_add h1 h2
          _ = 1 := by
              have : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = 4 * (4 : ℝ≥0∞)⁻¹ := by ring
              rw [this, ENNReal.mul_inv_cancel (by norm_num) (by simp)]
      by_contra h0; push Not at h0
      have hzero : P FourArm = 0 := nonpos_iff_eq_zero.mp h0
      have hc1 : P FourArmᶜ = 1 := by
        rw [measure_compl hFour_meas (measure_ne_top P _), measure_univ, hzero, tsub_zero]
      rw [hc1] at hcompl_lt; exact lt_irrefl _ hcompl_lt
    -- Step 4: Rewire F_z R to false ⇒ HasAtLeastKInfClusters 2, contradicting burton_keane!
    have hrew : ∀ ω ∈ FourArm, rewire (F_z R) (fun _ => false) ω ∈ {ω | HasAtLeastKInfClusters 2 ω} := by
      rintro ω ⟨⟨⟨hL, hR'⟩, hT⟩, hB⟩
      let ω' := rewire (F_z R) (fun _ => false) ω
      have hgwP : graphWithout ω' (F_z R) = graphWithout ω (F_z R) := by
        ext p q; simp only [graphWithout]
        exact exists_congr fun b => and_congr_right fun hb => by simp [ω', rewire, hb]
      have hgwD : graphWithout (dualConfig ω') (boxBonds R) = graphWithout (dualConfig ω) (boxBonds R) := by
        ext p q; simp only [graphWithout]
        refine exists_congr fun b => and_congr_right fun hb => ?_
        have hdb : dualBond b ∉ F_z R := by
          intro hm; obtain ⟨e, he, hde⟩ := Finset.mem_image.mp hm
          exact hb ((dualBond.injective hde) ▸ he)
        simp [dualConfig, ω', rewire, hdb]
      obtain ⟨vL, hvL, hvL_inf⟩ := hL
      obtain ⟨vR, hvR, hvR_inf⟩ := hR'
      obtain ⟨vT, hvT, hvT_inf⟩ := hT
      obtain ⟨vB, hvB, hvB_inf⟩ := hB
      obtain ⟨yL, hyL_Icc, rfl⟩ := Finset.mem_image.mp hvL
      obtain ⟨yR, hyR_Icc, rfl⟩ := Finset.mem_image.mp hvR
      obtain ⟨xT, hxT_Icc, rfl⟩ := Finset.mem_image.mp hvT
      obtain ⟨xB, hxB_Icc, rfl⟩ := Finset.mem_image.mp hvB
      have hyL := Finset.mem_Icc.mp hyL_Icc
      have hyR := Finset.mem_Icc.mp hyR_Icc
      have hxT := Finset.mem_Icc.mp hxT_Icc
      have hxB := Finset.mem_Icc.mp hxB_Icc
      have hinfL : InfConn ω' (-(R : ℤ), yL) := by
        rw [infConn_iff]; intro n
        obtain ⟨z, hz, hr⟩ := hvL_inf n
        rw [← hgwP] at hr
        exact ⟨z, hz, hr.mono (graphWithout_le_primal ω' (F_z R))⟩
      have hinfR : InfConn ω' ((R : ℤ) + 1, yR) := by
        rw [infConn_iff]; intro n
        obtain ⟨z, hz, hr⟩ := hvR_inf n
        rw [← hgwP] at hr
        exact ⟨z, hz, hr.mono (graphWithout_le_primal ω' (F_z R))⟩
      -- Show ¬ (primalGraph ω').Reachable (-R, yL) (R + 1, yR) via ZMod 2 crossing contradiction!
      have hdisj_LR : ¬ (primalGraph ω').Reachable (-(R : ℤ), yL) ((R : ℤ) + 1, yR) := by
        rintro ⟨p0⟩
        let p := p0.toPath
        obtain ⟨S_ext, hSext_open, hSext_deg⟩ := primalPath_bondSet p.1 p.2.edges_nodup
        have hSext_disj : Disjoint S_ext (H_bonds R yL yR) := by
          rw [Finset.disjoint_left]; intro b hb1 hb2
          have hb_open := hSext_open b hb1
          have hb_Fz : b ∈ F_z R := H_bonds_subset_F_z (by exact_mod_cast hR2) hyL hyR hb2
          simp [ω', rewire, hb_Fz] at hb_open
        let S : Finset Bond := S_ext ∪ H_bonds R yL yR
        have hS_closed : IsClosedChain S := by
          intro u v
          change degAt S (u, v) = 0
          rw [degAt_union_disjoint hSext_disj, hSext_deg, degAt_H_bonds (by exact_mod_cast hR2)]
          exact (by decide : ∀ a b : ZMod 2, (a + b) + (a + b) = 0) _ _
        let M : ℕ := max (R + 2) (S.sup (fun b : Bond => max b.2.1.natAbs b.2.2.natAbs) + 2)
        have hM_bound : ∀ b ∈ S, |b.2.1| < (M : ℤ) ∧ |b.2.2| < (M : ℤ) := by
          intro b hb
          have h1 : max b.2.1.natAbs b.2.2.natAbs ≤ S.sup (fun b : Bond => max b.2.1.natAbs b.2.2.natAbs) :=
            Finset.le_sup (f := fun b : Bond => max b.2.1.natAbs b.2.2.natAbs) hb
          have hx : |b.2.1| = (b.2.1.natAbs : ℤ) := Int.abs_eq_natAbs _
          have hy : |b.2.2| = (b.2.2.natAbs : ℤ) := Int.abs_eq_natAbs _
          dsimp only [M]; omega
        obtain ⟨p_out, hp_out, ⟨wT_raw⟩⟩ := hvT_inf M
        obtain ⟨q_out, hq_out, ⟨wB_raw⟩⟩ := hvB_inf M
        rw [← hgwD] at wT_raw wB_raw
        have hle_grid : graphWithout (dualConfig ω') (boxBonds R) ≤ gridGraph :=
          (graphWithout_le_primal _ _).trans (primalGraph_le_grid _)
        have hzero_arm : ∀ {u v : ℤ × ℤ} (t : (graphWithout (dualConfig ω') (boxBonds R)).Walk u v),
            walkCrossings S (t.mapLe hle_grid) = 0 := by
          intro u v t
          induction t with
          | nil => rfl
          | @cons a c b hadj t' ih =>
            simp only [SimpleGraph.Walk.mapLe, SimpleGraph.Walk.map_cons, walkCrossings]
            obtain ⟨e, he_notBox, he_open, hbp⟩ := hadj
            have heb : edgeBond a c = e := edgeBond_eq_of_endpoints hbp
            have hnotS : dualBond e ∉ S := by
              intro hm; rcases Finset.mem_union.mp hm with hm1 | hm2
              · have h1 := hSext_open (dualBond e) hm1
                simp [dualConfig, h1] at he_open
              · have h2 := H_bonds_subset_F_z (by exact_mod_cast hR2) hyL hyR hm2
                obtain ⟨e0, he0, hde⟩ := Finset.mem_image.mp h2
                exact he_notBox ((dualBond.injective hde) ▸ he0)
            change bondInd S (dualBond (edgeBond a c)) + walkCrossings S (t'.mapLe hle_grid) = 0
            rw [heb, ih, show bondInd S (dualBond e) = 0 by simp [bondInd, hnotS], add_zero]
        obtain ⟨h00, hno0, hnoR, hnoNR⟩ := H_bonds_crossing_props (by exact_mod_cast hR2) hyL hyR
        obtain ⟨w_top, hw_top⟩ := exists_horizGridWalk (R : ℤ) (0 - xT).natAbs xT 0 rfl
        obtain ⟨w_bot, hw_bot⟩ := exists_horizGridWalk (-(R : ℤ)) (xB - 0).natAbs 0 xB rfl
        obtain ⟨w_mid0, hw_mid0⟩ := exists_vertGridWalkDown 0 S (2 * R) (-(R : ℤ))
        have hR_eq : -(R : ℤ) + ((2 * R : ℕ) : ℤ) = (R : ℤ) := by omega
        have hR_pt : ((0 : ℤ), -(R : ℤ) + ((2 * R : ℕ) : ℤ)) = ((0 : ℤ), (R : ℤ)) := Prod.ext rfl hR_eq
        let w_mid : gridGraph.Walk (0, (R : ℤ)) (0, -(R : ℤ)) := w_mid0.copy hR_pt rfl
        have hcross_top : walkCrossings S w_top = 0 := by
          refine walkCrossings_eq_zero_of_forall w_top fun d hd => ?_
          obtain ⟨u, hu1, hu2, he⟩ := hw_top d hd
          rw [he]; simp only [dualBond, Equiv.coe_fn_mk]
          intro hm; rcases Finset.mem_union.mp hm with hm1 | hm2
          · have hb_Fz : (true, (u + 1, (R : ℤ))) ∈ F_z R := by
              rw [mem_F_z_iff]; left; simp only [bondU, mem_B0_iff]; omega
            have := hSext_open _ hm1; simp [ω', rewire, hb_Fz] at this
          · exact hnoR (u + 1) hm2
        have hcross_bot : walkCrossings S w_bot = 0 := by
          refine walkCrossings_eq_zero_of_forall w_bot fun d hd => ?_
          obtain ⟨u, hu1, hu2, he⟩ := hw_bot d hd
          rw [he]; simp only [dualBond, Equiv.coe_fn_mk]
          intro hm; rcases Finset.mem_union.mp hm with hm1 | hm2
          · have hb_Fz : (true, (u + 1, -(R : ℤ))) ∈ F_z R := by
              rw [mem_F_z_iff]; right; simp only [bondV, mem_B0_iff]; omega
            have := hSext_open _ hm1; simp [ω', rewire, hb_Fz] at this
          · exact hnoNR (u + 1) hm2
        have hcross_mid : walkCrossings S w_mid = 1 := by
          have hcopy : walkCrossings S w_mid = walkCrossings S w_mid0 :=
            walkCrossings_copy w_mid0 hR_pt rfl
          rw [hcopy, hw_mid0, hR_eq, Finset.sum_eq_single (0 : ℤ)]
          · simp [bondInd, S, h00]
          · intro m hm hm0
            have hm' := Finset.mem_Ioc.mp hm
            have hnotS : (false, (0, m)) ∉ S := by
              intro hmem; rcases Finset.mem_union.mp hmem with hm1 | hm2
              · have hb_Fz : (false, (0, m)) ∈ F_z R := by
                  rw [mem_F_z_iff]; left; simp only [bondU, mem_B0_iff]; omega
                have := hSext_open _ hm1; simp [ω', rewire, hb_Fz] at this
              · exact hno0 m hm0 hm2
            simp [bondInd, hnotS]
          · intro h0; exfalso; exact h0 (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)
        let W : gridGraph.Walk p_out q_out :=
          (wT_raw.reverse.mapLe hle_grid).append
            (w_top.append (w_mid.append (w_bot.append (wB_raw.mapLe hle_grid))))
        have hW1 : walkCrossings S W = 1 := by
          simp only [W, walkCrossings_append, hzero_arm wT_raw.reverse, hzero_arm wB_raw,
            hcross_top, hcross_bot, hcross_mid, zero_add, add_zero]
        have hW0 : walkCrossings S W = 0 := by
          rw [walkCrossings_eq_parity_add hS_closed W,
            parity_eq_zero_of_outside S hS_closed M hM_bound p_out hp_out,
            parity_eq_zero_of_outside S hS_closed M hM_bound q_out hq_out, add_zero]
        exact absurd (hW1.symm.trans hW0) (by decide)
      refine ⟨![(-(R : ℤ), yL), ((R : ℤ) + 1, yR)], ?_, ?_⟩
      · intro i; fin_cases i
        · exact hinfL
        · exact hinfR
      · intro i j hij; fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hdisj_LR
        · exact fun h => hdisj_LR h.symm
        · exact absurd rfl hij
    have hfe := finite_energy (F_z R) (fun _ => false) hFour_meas hrew
    rw [burton_keane] at hfe
    have hpos_lhs : 0 < ((2 : ℝ≥0∞)⁻¹) ^ (F_z R).card * P FourArm :=
      ENNReal.mul_pos (pow_ne_zero _ (by simp)) hFour_pos.ne'
    exact not_lt_of_ge hfe hpos_lhs

/-! ### Section 7: Final Assembly (`Measure.infinitePi (fun _ => coin) surroundingCycleEvent = 1`) -/

private lemma drawing_map_phiHom {ω₀ : ℤ × ℤ → Bool} {S : Finset Bond}
    (hle : chainGraph S ≤ primalGraph (toConfig ω₀)) {u v : ℤ × ℤ} (w : (chainGraph S).Walk u v) :
    planeHomeo '' drawing ((w.mapLe hle).map (phiHom ω₀)) = chainDrawing (walkBonds w) := by
  induction w with
  | nil => simp [drawing, walkBonds, chainDrawing]
  | @cons a b c hadj w' ih =>
    have hmap : ((SimpleGraph.Walk.cons hadj w').mapLe hle).map (phiHom ω₀) =
        SimpleGraph.Walk.cons ((phiHom ω₀).map_rel (hle hadj)) ((w'.mapLe hle).map (phiHom ω₀)) := rfl
    rw [hmap]
    have hdraw : drawing (SimpleGraph.Walk.cons ((phiHom ω₀).map_rel (hle hadj)) ((w'.mapLe hle).map (phiHom ω₀))) =
        segment ℝ (toPlane (phi a)) (toPlane (phi b)) ∪ drawing ((w'.mapLe hle).map (phiHom ω₀)) := by
      ext p
      simp only [drawing, SimpleGraph.Walk.darts_cons, List.mem_cons, mem_iUnion, mem_union, exists_prop]
      constructor
      · rintro ⟨d, rfl | hd, hp⟩
        · exact Or.inl hp
        · exact Or.inr ⟨d, hd, hp⟩
      · rintro (hp | ⟨d, hd, hp⟩)
        · exact ⟨⟨(phi a, phi b), (phiHom ω₀).map_rel (hle hadj)⟩, Or.inl rfl, hp⟩
        · exact ⟨d, Or.inr hd, hp⟩
    rw [hdraw, Set.image_union, ih]
    have hchain : chainDrawing (walkBonds (SimpleGraph.Walk.cons hadj w')) =
        bondSeg (edgeBond a b) ∪ chainDrawing (walkBonds w') := by
      ext q; simp [chainDrawing, walkBonds]
    rw [hchain]
    congr 1
    obtain ⟨e, _, hbp⟩ := hadj
    rw [edgeBond_eq_of_endpoints hbp]
    rcases hbp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact planeHomeo_image_segment_bond e
    · rw [segment_symm]; exact planeHomeo_image_segment_bond e

private lemma finite_dual_cluster_imp_surrounds {ω₀ : ℤ × ℤ → Bool}
    (hfin : ¬ InfConn (dualConfig (toConfig ω₀)) (0, -1)) :
    ω₀ ∈ surroundingCycleEvent := by
  classical
  rw [infConn_iff] at hfin; push Not at hfin
  obtain ⟨N₀, hN₀⟩ := hfin
  let N : ℕ := max N₀ 2
  have hbound : ∀ p : ℤ × ℤ, (dualGraph (toConfig ω₀)).Reachable (0, -1) p → p ∈ box N := by
    intro p hp
    have hnot : ¬ ((N₀ : ℤ) ≤ |p.1| ∨ (N₀ : ℤ) ≤ |p.2|) := fun h => hN₀ p h hp
    push Not at hnot
    have h1 := abs_lt.mp hnot.1; have h2 := abs_lt.mp hnot.2
    rw [mem_box_iff]; dsimp only [N]; omega
  let C : Finset (ℤ × ℤ) := (box N).filter (fun p => (dualGraph (toConfig ω₀)).Reachable (0, -1) p)
  have h0C : (0, -1) ∈ C := Finset.mem_filter.mpr ⟨hbound (0, -1) (.refl _), .refl _⟩
  have hC_closed : ∀ p ∈ C, ∀ q, (dualGraph (toConfig ω₀)).Adj p q → q ∈ C := by
    intro p hp q hpq
    have hreach : (dualGraph (toConfig ω₀)).Reachable (0, -1) q :=
      (Finset.mem_filter.mp hp).2.trans (SimpleGraph.Walk.cons hpq .nil).reachable
    exact Finset.mem_filter.mpr ⟨hbound q hreach, hreach⟩
  let S : Finset Bond := dualBoundary C
  have hS_closed : IsClosedChain S := dualBoundary_isClosedChain C
  have hS_par : parity S (0, -1) = 1 := dualBoundary_parity_one C h0C
  have hS_open : ∀ b ∈ S, toConfig ω₀ b = true := dualBoundary_open hC_closed
  obtain ⟨v, w, hw_cyc, hw_closed, hw_par⟩ := closedChain_exists_odd_cycle S.card S rfl hS_closed hS_par
  have hle : chainGraph S ≤ primalGraph (toConfig ω₀) :=
    fun x y ⟨b, hb, hbp⟩ => ⟨b, hS_open b hb, hbp⟩
  let w' : (coinGraph ω₀).Walk (phi v) (phi v) := (w.mapLe hle).map (phiHom ω₀)
  have hw'_cyc : w'.IsCycle := by
    have h1 : (w.mapLe hle).IsCycle :=
      (SimpleGraph.Walk.isCycle_map_iff_of_injective Function.injective_id).mpr hw_cyc
    exact (SimpleGraph.Walk.isCycle_map_iff_of_injective phi_injective).mpr h1
  have himg : planeHomeo '' drawing w' = chainDrawing (walkBonds w) := drawing_map_phiHom hle w
  obtain ⟨hnot_in, hbdd⟩ := surrounds_chainDrawing (walkBonds w) hw_closed hw_par
  rw [← planeHomeo_target] at hnot_in hbdd
  refine ⟨phi v, w', hw'_cyc, ?_, ?_⟩
  · intro hmem; exact hnot_in (himg ▸ Set.mem_image_of_mem planeHomeo hmem)
  · have hsub_img : planeHomeo '' connectedComponentIn (drawing w')ᶜ target ⊆
        connectedComponentIn (chainDrawing (walkBonds w))ᶜ (planeHomeo target) := by
      have hconn : IsConnected (planeHomeo '' connectedComponentIn (drawing w')ᶜ target) :=
        ⟨⟨planeHomeo target, Set.mem_image_of_mem _ (mem_connectedComponentIn fun h =>
          hnot_in (himg ▸ Set.mem_image_of_mem _ h))⟩,
          isPreconnected_connectedComponentIn.image planeHomeo planeHomeo.continuous.continuousOn⟩
      have hsub_compl : planeHomeo '' connectedComponentIn (drawing w')ᶜ target ⊆
          (chainDrawing (walkBonds w))ᶜ := by
        rintro _ ⟨q, hq, rfl⟩ hmem
        rw [← himg] at hmem
        obtain ⟨q', hq', heq⟩ := hmem
        exact connectedComponentIn_subset _ _ hq (planeHomeo.injective heq ▸ hq')
      exact hconn.isPreconnected.subset_connectedComponentIn
        (Set.mem_image_of_mem _ (mem_connectedComponentIn fun h =>
          hnot_in (himg ▸ Set.mem_image_of_mem _ h))) hsub_compl
    have hsub : connectedComponentIn (drawing w')ᶜ target ⊆
        planeHomeo.symm '' connectedComponentIn (chainDrawing (walkBonds w))ᶜ (planeHomeo target) := by
      intro q hq
      exact ⟨planeHomeo q, hsub_img (Set.mem_image_of_mem _ hq), planeHomeo.symm_apply_apply q⟩
    exact (isBounded_image_planeHomeo_symm hbdd).subset hsub

private theorem main_proof : Measure.infinitePi (fun _ : ℤ × ℤ => coin) surroundingCycleEvent = 1 := by
  have hinf0 : P {ω | InfConn ω (0, -1)} = 0 := by
    refine le_antisymm ((measure_mono ?_).trans zhang_no_infinite_cluster.le) bot_le
    intro ω hω
    exact ⟨fun _ => (0, -1), fun _ => hω, fun i j hij => absurd (Subsingleton.elim i j) hij⟩
  have hdual0 : P {ω | InfConn (dualConfig ω) (0, -1)} = 0 := by
    have hpre : {ω | InfConn (dualConfig ω) (0, -1)} = dualConfig ⁻¹' {ω | InfConn ω (0, -1)} := rfl
    rw [hpre, measurePreserving_dualConfig.measure_preimage
      (measurableSet_infConn (0, -1)).nullMeasurableSet, hinf0]
  have hdual1 : P {ω | ¬ InfConn (dualConfig ω) (0, -1)} = 1 := by
    have hm : MeasurableSet {ω | InfConn (dualConfig ω) (0, -1)} :=
      measurePreserving_dualConfig.measurable (measurableSet_infConn (0, -1))
    change P {ω | InfConn (dualConfig ω) (0, -1)}ᶜ = 1
    rw [measure_compl hm (measure_ne_top P _), measure_univ, hdual0, tsub_zero]
  have hpull1 : Measure.infinitePi (fun _ : ℤ × ℤ => coin)
      (toConfig ⁻¹' {ω | ¬ InfConn (dualConfig ω) (0, -1)}) = 1 := by
    have hm : MeasurableSet {ω | ¬ InfConn (dualConfig ω) (0, -1)} :=
      (measurePreserving_dualConfig.measurable (measurableSet_infConn (0, -1))).compl
    rw [measurePreserving_toConfig.measure_preimage hm.nullMeasurableSet, hdual1]
  have hsub : toConfig ⁻¹' {ω | ¬ InfConn (dualConfig ω) (0, -1)} ⊆ surroundingCycleEvent :=
    fun _ hω => finite_dual_cluster_imp_surrounds hω
  exact le_antisymm prob_le_one (hpull1 ▸ measure_mono hsub)

end OMA.P510770

theorem OMA.solution : type_of% @OMA.S_mo_510770.main :=
  OMA.P510770.main_proof
