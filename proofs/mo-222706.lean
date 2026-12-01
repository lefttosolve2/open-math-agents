import OMAStatements.S_mo_222706

open OMA.S_mo_222706

private def PairCyclic (R : Type*) [Ring R] : Prop :=
  ∃ a b : R, ∀ x y : R, ∃ r : R, r * a = x ∧ r * b = y

private lemma pair_criterion (R : Type*) [Ring R] :
    AllFiniteCyclic R ↔ PairCyclic R := by
  constructor
  · intro h
    obtain ⟨⟨a, b⟩, hab⟩ := h (R × R)
    refine ⟨a, b, fun x y => ?_⟩
    obtain ⟨r, hr⟩ := (Submodule.span_singleton_eq_top_iff R (a, b)).mp hab (x, y)
    exact ⟨r, congrArg Prod.fst hr, congrArg Prod.snd hr⟩
  · rintro ⟨a, b, hab⟩ M _ _ _
    have freeCyclic (n : ℕ) : ∃ w : Fin n → R, ∀ x : Fin n → R, ∃ r : R, r • w = x := by
      induction n with
      | zero =>
        exact ⟨0, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
      | succ n ih =>
        obtain ⟨w, hw⟩ := ih
        refine ⟨Fin.cons a (b • w), fun x => ?_⟩
        obtain ⟨y, hy⟩ := hw (fun i => x i.succ)
        obtain ⟨r, ha, hb⟩ := hab (x 0) y
        refine ⟨r, funext fun i => Fin.cases ?_ (fun j => ?_) i⟩
        · simpa using ha
        · simpa only [Pi.smul_apply, Fin.cons_succ, smul_eq_mul, ← mul_assoc, hb]
            using congrFun hy j
    obtain ⟨n, f, hf⟩ := (Submodule.fg_iff_exists_fin_linearMap R M).mp Module.Finite.fg_top
    obtain ⟨w, hw⟩ := freeCyclic n
    refine ⟨f w, (Submodule.span_singleton_eq_top_iff R (f w)).mpr fun m => ?_⟩
    obtain ⟨x, rfl⟩ := (LinearMap.range_eq_top.mp hf) m
    obtain ⟨r, hr⟩ := hw x
    exact ⟨r, by rw [← map_smul, hr]⟩

private lemma pair_split (R : Type*) [Ring R] :
    PairCyclic R ↔ ∃ (p : R →ₗ[R] R × R) (s : R × R →ₗ[R] R),
      p.comp s = LinearMap.id := by
  constructor
  · rintro ⟨a, b, hab⟩
    obtain ⟨c, hc₁, hc₂⟩ := hab 1 0
    obtain ⟨d, hd₁, hd₂⟩ := hab 0 1
    let p := (LinearMap.id : R →ₗ[R] R).smulRight (a, b)
    let s := ((LinearMap.id : R →ₗ[R] R).smulRight c).coprod
      ((LinearMap.id : R →ₗ[R] R).smulRight d)
    refine ⟨p, s, LinearMap.ext fun x => ?_⟩
    apply Prod.ext
    · change (x.1 * c + x.2 * d) * a = x.1
      simp [add_mul, mul_assoc, hc₁, hd₁]
    · change (x.1 * c + x.2 * d) * b = x.2
      simp [add_mul, mul_assoc, hc₂, hd₂]
  · rintro ⟨p, s, hs⟩
    refine ⟨(p 1).1, (p 1).2, fun x y => ?_⟩
    have hmap : s (x, y) • p 1 = (x, y) := by
      rw [← map_smul, smul_eq_mul, mul_one]
      exact LinearMap.congr_fun hs (x, y)
    exact ⟨s (x, y), congrArg Prod.fst hmap, congrArg Prod.snd hmap⟩

private lemma pair_relations (R : Type*) [Ring R] :
    PairCyclic R ↔ ∃ a b c d : R, c * a = 1 ∧ c * b = 0 ∧ d * a = 0 ∧ d * b = 1 := by
  constructor
  · rintro ⟨a, b, h⟩
    obtain ⟨c, hc₁, hc₂⟩ := h 1 0
    obtain ⟨d, hd₁, hd₂⟩ := h 0 1
    exact ⟨a, b, c, d, hc₁, hc₂, hd₁, hd₂⟩
  · rintro ⟨a, b, c, d, hc₁, hc₂, hd₁, hd₂⟩
    exact ⟨a, b, fun x y => ⟨x * c + y * d, by simp [add_mul, mul_assoc, *],
      by simp [add_mul, mul_assoc, *]⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_222706.main := by
  intro R _
  refine ⟨(pair_criterion R).trans (pair_split R), ?_⟩
  rw [pair_criterion R, pair_criterion Rᵐᵒᵖ, pair_relations R, pair_relations Rᵐᵒᵖ]
  constructor
  · rintro ⟨a, b, c, d, hc₁, hc₂, hd₁, hd₂⟩
    exact ⟨.op c, .op d, .op a, .op b, congrArg MulOpposite.op hc₁,
      congrArg MulOpposite.op hd₁, congrArg MulOpposite.op hc₂, congrArg MulOpposite.op hd₂⟩
  · rintro ⟨a, b, c, d, hc₁, hc₂, hd₁, hd₂⟩
    exact ⟨c.unop, d.unop, a.unop, b.unop, congrArg MulOpposite.unop hc₁,
      congrArg MulOpposite.unop hd₁, congrArg MulOpposite.unop hc₂, congrArg MulOpposite.unop hd₂⟩
