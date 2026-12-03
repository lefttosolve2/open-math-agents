import OMAStatements.S_mo_134188

namespace D8Coupled
open OMA.S_mo_134188
lemma sum_prod_erase {I : Type*} [Fintype I] [DecidableEq I] (a r : I → ℝ) (hr : ∀ i,r i ≠ 0) :
    (∑ i,a i/r i)*(∏ i,r i)=∑ i,a i*∏ h ∈ Finset.univ.erase i,r h := by
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.mul_prod_erase Finset.univ r (Finset.mem_univ i)]
  field_simp [hr i] <;> ring
lemma poly_iff {n : ℕ} (φ : Mat n) (X y : Vec n) : polynomialSystem φ X y ↔
    (∀ j,y j ≠ 0) ∧ (∀ i,rowForm φ X y i ≠ 0) ∧
      ∀ j,y j*(∑ i,φ i j*X i/rowForm φ X y i)=1 := by
  constructor
  · rintro ⟨hy,hr,he⟩
    refine ⟨hy,hr,?_⟩
    intro j
    have hp : (∏ i,rowForm φ X y i) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => hr i)
    apply mul_right_cancel₀ hp
    calc
      (y j*(∑ i,φ i j*X i/rowForm φ X y i))*(∏ i,rowForm φ X y i)=
          y j*(∑ i,φ i j*X i*∏ h ∈ Finset.univ.erase i,rowForm φ X y h) := by
            rw [mul_assoc,sum_prod_erase _ _ hr]
      _=∏ i,rowForm φ X y i := he j
      _=1*(∏ i,rowForm φ X y i) := by simp
  · rintro ⟨hy,hr,he⟩
    refine ⟨hy,hr,?_⟩
    intro j
    calc
      y j*(∑ i,φ i j*X i*∏ h ∈ Finset.univ.erase i,rowForm φ X y h)=
          (y j*(∑ i,φ i j*X i/rowForm φ X y i))*(∏ i,rowForm φ X y i) := by
            rw [mul_assoc,sum_prod_erase _ _ hr]
      _=∏ i,rowForm φ X y i := by rw [he j,one_mul]
lemma row_scale {n : ℕ} (φ : Mat n) (X y : Vec n) (c : ℝ) (i : Fin (n+1)) :
    rowForm φ X (fun j => c*y j) i=c*rowForm φ X y i := by
  simp only [rowForm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  ring
lemma row_div {n : ℕ} (φ : Mat n) (X y : Vec n) (c : ℝ) (i : Fin (n+1)) :
    rowForm φ X (fun j => y j/c) i=rowForm φ X y i/c := by
  simp only [rowForm,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j hj
  ring
lemma sum_div_common {I : Type*} [Fintype I] (a r : I → ℝ) (c : ℝ) :
    (∑ i,a i/(c*r i))=c⁻¹*(∑ i,a i/r i) := by
  simp only [div_eq_mul_inv,mul_inv_rev,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring
lemma sum_div_div {I : Type*} [Fintype I] (a r : I → ℝ) (c : ℝ) :
    (∑ i,a i/(r i/c))=c*(∑ i,a i/r i) := by
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  ring
end D8Coupled

namespace D8Coupled
open OMA.S_mo_134188
lemma whole : ∀ (n : ℕ) (φ : Mat n) (X Φ Ω : Vec n),solves φ X Φ Ω ↔
    ∃ (y : Vec n) (c : ℝ),c ≠ 0 ∧ y 0=1 ∧ polynomialSystem φ X y ∧
      (∀ i,Φ i=c*rowForm φ X y i) ∧ (∀ j,Ω j=(c*y j)⁻¹) := by
  intro n φ X Φ Ω
  constructor
  · rintro ⟨hnz,hΦ,hΩ⟩
    let w : Vec n := fun j => (Ω j)⁻¹
    let c : ℝ := w 0
    let y : Vec n := fun j => w j/c
    have hc : c ≠ 0 := inv_ne_zero (hnz 0).2
    have hy (j) : y j ≠ 0 := div_ne_zero (inv_ne_zero (hnz j).2) hc
    have hy0 : y 0=1 := by change c/c=1;exact div_self hc
    have hrows (i) : rowForm φ X y i=Φ i/c := by
      have hw : rowForm φ X w i=Φ i := by
        simpa only [rowForm,w,div_eq_mul_inv] using (hΦ i).symm
      exact (row_div φ X w c i).trans (congrArg (fun r : ℝ => r/c) hw)
    have hr (i) : rowForm φ X y i ≠ 0 := by
      rw [hrows]
      exact div_ne_zero (hnz i).1 hc
    have hp (i) : Φ i=c*rowForm φ X y i := by
      rw [hrows]
      field_simp [hc] <;> ring
    have hcy (j) : c*y j=w j := by
      dsimp only [y]
      field_simp [hc] <;> ring
    have ho (j) : Ω j=(c*y j)⁻¹ := by
      rw [hcy]
      simp only [w,inv_inv]
    have hrec (j) : y j*(∑ i,φ i j*X i/rowForm φ X y i)=1 := by
      have hs : (∑ i,φ i j*X i/rowForm φ X y i)=c*Ω j := by
        simp_rw [hrows]
        rw [sum_div_div (fun i => φ i j*X i) Φ c]
        exact congrArg (fun r : ℝ => c*r) (hΩ j).symm
      rw [hs]
      change ((Ω j)⁻¹/c)*(c*Ω j)=1
      field_simp [hc,(hnz j).2] <;> ring
    exact ⟨y,c,hc,hy0,(poly_iff φ X y).mpr ⟨hy,hr,hrec⟩,hp,ho⟩
  · rintro ⟨y,c,hc,hy0,hpoly,hΦ,hΩ⟩
    obtain ⟨hy,hr,hrec⟩ := (poly_iff φ X y).mp hpoly
    refine ⟨?_,?_,?_⟩
    · intro i
      constructor
      · rw [hΦ i]
        exact mul_ne_zero hc (hr i)
      · rw [hΩ i]
        exact inv_ne_zero (mul_ne_zero hc (hy i))
    · intro i
      rw [hΦ i]
      calc
        c*rowForm φ X y i=rowForm φ X (fun j => c*y j) i := (row_scale φ X y c i).symm
        _=∑ j,φ i j*X j/Ω j := by
          unfold rowForm
          apply Finset.sum_congr rfl
          intro j hj
          rw [hΩ j]
          simp only [div_eq_mul_inv,inv_inv]
    · intro j
      have hfrac : (∑ i,φ i j*X i/rowForm φ X y i)=(y j)⁻¹ := by
        apply mul_left_cancel₀ (hy j)
        calc
          y j*(∑ i,φ i j*X i/rowForm φ X y i)=1 := hrec j
          _=y j*(y j)⁻¹ := (mul_inv_cancel₀ (hy j)).symm
      calc
        Ω j=(c*y j)⁻¹ := hΩ j
        _=c⁻¹*(y j)⁻¹ := by rw [mul_inv_rev,mul_comm]
        _=c⁻¹*(∑ i,φ i j*X i/rowForm φ X y i) := by rw [hfrac]
        _=∑ i,φ i j*X i/(c*rowForm φ X y i) := (sum_div_common _ _ c).symm
        _=∑ i,φ i j*X i/Φ i := by simp_rw [hΦ]
end D8Coupled

theorem OMA.solution : type_of% @OMA.S_mo_134188.main := D8Coupled.whole
