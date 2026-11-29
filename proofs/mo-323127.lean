import OMAStatements.S_mo_323127

open OMA.S_mo_323127 Set

private noncomputable def distribution : Parameter → PMF ℝ
  | .coin => (PMF.uniformOfFintype Bool).map (fun b => if b then 1 else 2)
  | .add p q => (distribution p).bind (fun x => (distribution q).map (fun y => x + y))
  | .mul p q => (distribution p).bind (fun x => (distribution q).map (fun y => x * y))

private theorem support_op (p q : PMF ℝ) (f : ℝ → ℝ → ℝ) :
    (p.bind (fun x => q.map (f x))).support = image2 f p.support q.support := by
  ext z
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff, mem_image2]

theorem OMA.solution : type_of% @OMA.S_mo_323127.main := by
  refine ⟨distribution, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  have h (p : Parameter) : (distribution p).support.Finite ∧
      ∃ x y : ℝ, x ∈ (distribution p).support ∧ y ∈ (distribution p).support ∧
        0 < x ∧ x < y := by
    induction p with
    | coin =>
      simp only [distribution, PMF.support_map, PMF.support_uniformOfFintype, top_eq_univ]
      refine ⟨finite_univ.image _, 1, 2, ?_, ?_, by norm_num, by norm_num⟩
      · exact ⟨true, mem_univ _, rfl⟩
      · exact ⟨false, mem_univ _, rfl⟩
    | add p q hp hq =>
      simp only [distribution, support_op]
      obtain ⟨hpf, x, y, hx, hy, hxp, hxy⟩ := hp
      obtain ⟨hqf, z, _, hz, _, hzp, _⟩ := hq
      exact ⟨hpf.image2 _ hqf, x + z, y + z, mem_image2_of_mem hx hz,
        mem_image2_of_mem hy hz, add_pos hxp hzp, add_lt_add_left hxy _⟩
    | mul p q hp hq =>
      simp only [distribution, support_op]
      obtain ⟨hpf, x, y, hx, hy, hxp, hxy⟩ := hp
      obtain ⟨hqf, z, _, hz, _, hzp, _⟩ := hq
      exact ⟨hpf.image2 _ hqf, x * z, y * z, mem_image2_of_mem hx hz,
        mem_image2_of_mem hy hz, mul_pos hxp hzp, mul_lt_mul_of_pos_right hxy hzp⟩
  intro p
  obtain ⟨hf, x, y, hx, hy, _, hxy⟩ := h p
  exact ⟨hf, x, y, hx, hy, hxy.ne⟩
