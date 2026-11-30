import OMAStatements.S_mo_263268

open OMA.S_mo_263268

theorem OMA.solution : type_of% @OMA.S_mo_263268.main := by
  intro X I B C _ _ _ _ _ _ _ π _ _ hcenter U _ _ c b _ hb_cont hπ hdiag hinv hcoc
  have hker : ∀ i j k x, x ∈ triple U i j k → defect b i j k x ∈ π.ker := by
    intro i j k x hx
    simp only [MonoidHom.mem_ker, defect, map_mul]
    rw [hπ i j x ⟨hx.1.1, hx.1.2⟩, hπ j k x ⟨hx.1.2, hx.2⟩, hπ k i x ⟨hx.2, hx.1.1⟩]
    exact hcoc i j k x hx
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i j k
    refine ⟨fun x hx => hker i j k x hx, ?_⟩
    have h1 : ContinuousOn (b i j) (triple U i j k) :=
      (hb_cont i j).mono fun x hx => ⟨hx.1.1, hx.1.2⟩
    have h2 : ContinuousOn (b j k) (triple U i j k) :=
      (hb_cont j k).mono fun x hx => ⟨hx.1.2, hx.2⟩
    have h3 : ContinuousOn (b k i) (triple U i j k) :=
      (hb_cont k i).mono fun x hx => ⟨hx.2, hx.1.1⟩
    exact (h1.mul h2).mul h3
  · intro i j k x hx
    constructor
    · have hd_center : defect b i j k x ∈ Subgroup.center B := hcenter (hker i j k x hx)
      have hcomm : b i j x * defect b i j k x = defect b i j k x * b i j x :=
        (Subgroup.mem_center_iff.mp hd_center) (b i j x)
      calc defect b j k i x
          = b j k x * b k i x * b i j x := rfl
        _ = (b i j x)⁻¹ * (b i j x * b j k x * b k i x) * b i j x := by group
        _ = (b i j x)⁻¹ * (defect b i j k x * b i j x) := by simp only [defect, mul_assoc]
        _ = (b i j x)⁻¹ * (b i j x * defect b i j k x) := by rw [← hcomm]
        _ = defect b i j k x := by group
    · calc defect b i k j x
          = b i k x * b k j x * b j i x := rfl
        _ = (b k i x)⁻¹ * (b j k x)⁻¹ * (b i j x)⁻¹ := by
            rw [hinv k i x ⟨hx.2, hx.1.1⟩, hinv j k x ⟨hx.1.2, hx.2⟩,
              hinv i j x ⟨hx.1.1, hx.1.2⟩]
        _ = (b i j x * b j k x * b k i x)⁻¹ := by group
        _ = (defect b i j k x)⁻¹ := rfl
  · intro i k x hx
    simp only [defect, hdiag i x hx.1, one_mul, hinv i k x hx, mul_inv_cancel]
  · intro i j k l x hi hj hk hl
    have hprod_ker : defect b l i j x * defect b l j k x ∈ π.ker :=
      π.ker.mul_mem (hker l i j x ⟨⟨hl, hi⟩, hj⟩) (hker l j k x ⟨⟨hl, hj⟩, hk⟩)
    have hprod_center : defect b l i j x * defect b l j k x ∈ Subgroup.center B :=
      hcenter hprod_ker
    have hcomm :
        b l i x * (defect b l i j x * defect b l j k x) =
        (defect b l i j x * defect b l j k x) * b l i x :=
      (Subgroup.mem_center_iff.mp hprod_center) (b l i x)
    have hrhs : defect b l i j x * defect b l j k x = b l i x * b i j x * b j k x * b k l x := by
      simp only [defect]
      rw [hinv l j x ⟨hl, hj⟩]
      group
    have hlhs : defect b i j k x * defect b i k l x = b i j x * b j k x * b k l x * b l i x := by
      simp only [defect]
      rw [hinv i k x ⟨hi, hk⟩]
      group
    calc defect b i j k x * defect b i k l x
        = b i j x * b j k x * b k l x * b l i x := hlhs
      _ = (b l i x)⁻¹ * (b l i x * b i j x * b j k x * b k l x) * b l i x := by group
      _ = (b l i x)⁻¹ * ((defect b l i j x * defect b l j k x) * b l i x) := by
          rw [← hrhs, mul_assoc]
      _ = (b l i x)⁻¹ * (b l i x * (defect b l i j x * defect b l j k x)) := by
          rw [← hcomm]
      _ = defect b l i j x * defect b l j k x := by group
