import OMAStatements.S_mo_323127

open OMA.S_mo_323127

private noncomputable def exprLaw : Parameter → PMF ℝ
  | .coin => (PMF.bernoulli (1 / 2) (by norm_num)).map (fun b => if b then 2 else 1)
  | .add p q => (exprLaw p).bind (fun x => (exprLaw q).map (fun y => x + y))
  | .mul p q => (exprLaw p).bind (fun x => (exprLaw q).map (fun y => x * y))

private def Good (d : PMF ℝ) : Prop :=
  d.support.Finite ∧ ∃ x y : ℝ, x ∈ d.support ∧ y ∈ d.support ∧ 0 < x ∧ x < y

private theorem good_combine (p q : PMF ℝ) (f : ℝ → ℝ → ℝ)
    (hp : Good p) (hq : Good q)
    (hpos : ∀ x y : ℝ, 0 < x → 0 < y → 0 < f x y)
    (hmono : ∀ x y z : ℝ, 0 < x → y < z → f x y < f x z) :
    Good (p.bind (fun x => q.map (f x))) := by
  rcases hp with ⟨hpf, a, b, ha, hb, hap, hab⟩
  rcases hq with ⟨hqf, c, d, hc, hd, hcp, hcd⟩
  unfold Good
  rw [PMF.support_bind]
  refine ⟨hpf.biUnion (fun x _ => ?_), f a c, f a d, ?_, ?_, hpos a c hap hcp,
    hmono a c d hap hcd⟩
  · rw [PMF.support_map]
    exact hqf.image _
  · exact Set.mem_iUnion₂.mpr ⟨a, ha, by rw [PMF.support_map]; exact ⟨c, hc, rfl⟩⟩
  · exact Set.mem_iUnion₂.mpr ⟨a, ha, by rw [PMF.support_map]; exact ⟨d, hd, rfl⟩⟩

private theorem exprGood (p : Parameter) : Good (exprLaw p) := by
  induction p with
  | coin =>
    unfold Good exprLaw
    rw [PMF.support_map, PMF.support_bernoulli]
    refine ⟨(Set.toFinite _).image _, 1, 2, ?_, ?_, by norm_num, by norm_num⟩
    · exact ⟨false, by norm_num, rfl⟩
    · exact ⟨true, by norm_num, rfl⟩
  | add p q hp hq =>
    exact good_combine _ _ (· + ·) hp hq (fun _ _ => add_pos)
      (fun x _ _ _ h => add_lt_add_right h x)
  | mul p q hp hq =>
    exact good_combine _ _ (· * ·) hp hq (fun _ _ => mul_pos)
      (fun _ _ _ hx h => mul_lt_mul_of_pos_left h hx)

theorem OMA.solution : type_of% @OMA.S_mo_323127.main := by
  refine ⟨exprLaw, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  intro p
  obtain ⟨hf, x, y, hx, hy, _, hxy⟩ := exprGood p
  exact ⟨hf, x, y, hx, hy, ne_of_lt hxy⟩
