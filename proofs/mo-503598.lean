import OMAStatements.S_mo_503598
import Mathlib
open Set MeasureTheory
open scoped ENNReal
theorem OMA.solution : type_of% @OMA.S_mo_503598.main := by
  classical
  rintro ⟨m,p,μ,hi,ht,htr,hbase,hdesc,hc,hr⟩
  letI : MeasurableSpace ℝ := m
  letI : MeasurableSpace (ℝ × ℝ) := p
  have hall (s : Set ℝ) : MeasurableSet s := by
    let B := (univ : Set ℝ) ×ˢ Ici (1:ℝ)
    let C := s ×ˢ Ico (0:ℝ) 1
    have h := hc B (B ∪ C) hbase (by
      intro x
      have hb : {y | (x,y) ∈ B} = Ici 1 := by ext y; simp [B]
      rw [hb]
      by_cases hx : x ∈ s
      · have he : {y | (x,y) ∈ B ∪ C} = Ici 0 := by
          ext y
          simp [B,C,hx, Set.mem_Ico, Set.mem_Ici]; grind
        rw [he]; exact ⟨hr 1,hr 0,by simp [ht]⟩
      · have he : {y | (x,y) ∈ B ∪ C} = Ici 1 := by ext y; simp [B,C,hx]
        rw [he]; exact ⟨hr 1,hr 1,rfl⟩)
    apply hdesc
    have he : (B ∪ C) \ B = C := by
      ext z
      simp [B,C, Set.mem_Ico, Set.mem_Ici]
    change MeasurableSet C
    rw [← he]; exact h.diff hbase
  let H : AddSubgroup ℝ := (Rat.castHom ℝ).toAddMonoidHom.range
  let f := QuotientAddGroup.mk' H
  let V : Set ℝ := range (fun c : ℝ ⧸ H => Quotient.out c)
  have uniq {a b : ℝ} (ha : a ∈ V) (hb : b ∈ V) (h : a-b ∈ H) : a=b := by
    obtain ⟨i,rfl⟩ := ha
    obtain ⟨j,rfl⟩ := hb
    have he := QuotientAddGroup.eq_iff_sub_mem.mpr h
    change (⟦i.out⟧ : ℝ ⧸ H) = ⟦j.out⟧ at he
    simpa using congrArg Quotient.out (by simpa only [Quotient.out_eq] using he : i=j)
  have nul (n : ℕ) : μ (V ∩ Ico (-(n:ℝ)) n) = 0 := by
    let W := V ∩ Ico (-(n:ℝ)) n
    let q (k : ℕ) : ℚ := 1 / ((k:ℚ)+1)
    let D (k : ℕ) := (fun x : ℝ => x+(q k:ℝ)) '' W
    have hd : Pairwise (Function.onFun Disjoint D) := by
      intro i j hij
      change Disjoint (D i) (D j)
      rw [Set.disjoint_left]
      rintro _ ⟨a,ha,rfl⟩ ⟨b,hb,he⟩
      have hab := uniq ha.1 hb.1 (show a-b ∈ H from ⟨q j-q i, by change ((q j-q i : ℚ):ℝ) = _; push_cast; linarith⟩)
      have he' : q i = q j := by exact_mod_cast (show (q i:ℝ) = q j by linarith)
      simp [q] at he'
      exact hij he'
    have hsub : (⋃ k, D k) ⊆ Ico (-(n:ℝ)) (n+2) := by
      intro x hx
      obtain ⟨k,a,ha,rfl⟩ := mem_iUnion.mp hx
      have hq : 0 ≤ (q k:ℝ) ∧ (q k:ℝ) ≤ 1 := by
        constructor
        · dsimp [q]
          positivity
        · have hk : (1 : ℚ) ≤ (k : ℚ) + 1 := by norm_num
          have hd : (0 : ℚ) < (k : ℚ) + 1 := by positivity
          have hq' : (1 : ℚ) / ((k : ℚ) + 1) ≤ 1 := by
            exact (div_le_iff₀ hd).2 (by linarith)
          change (((1 / ((k : ℚ) + 1) : ℚ) : ℝ) ≤ 1)
          exact_mod_cast hq'
      exact ⟨by linarith [ha.2.1], by linarith [ha.2.2]⟩
    by_contra hn
    have hh := measure_mono (μ := μ) hsub
    rw [measure_iUnion hd (fun k => hall _)] at hh
    have htop : (∑' k : ℕ, μ W) = ⊤ := ENNReal.tsum_const_eq_top_of_ne_zero hn
    simp only [D,htr W (hall W),(hi _ _).2,htop,top_le_iff] at hh
    exact ENNReal.ofReal_ne_top hh
  have hv : μ V = 0 := by
    apply measure_mono_null _ (measure_iUnion_null nul)
    intro x hx
    obtain ⟨n,hn⟩ := exists_nat_gt |x|
    exact mem_iUnion.mpr ⟨n,hx,by linarith [neg_abs_le x],by linarith [le_abs_self x]⟩
  have hcov : Ico (0:ℝ) 1 ⊆ ⋃ q : ℚ, (fun x : ℝ => x+(q:ℝ)) '' V := by
    intro x _
    let c := f x
    have he : x-c.out ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp (Quotient.out_eq c).symm
    obtain ⟨q,hq⟩ := he
    change (q:ℝ) = x-c.out at hq
    exact mem_iUnion.mpr ⟨q,c.out,⟨c,rfl⟩,by linarith⟩
  have := measure_mono_null hcov (measure_iUnion_null (fun q : ℚ => (htr V (hall V) q).trans hv))
  simp [(hi _ _).2] at this
