import OMAStatements.S_mo_436256
namespace OMAProof_mo_436256
open OMA.S_mo_436256 MeasureTheory Real
variable {E : Type} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    {U V W : Submodule ℝ E} {A B : E → ℝ} {a b θ s : ℝ}
    {w : Fin n → ℝ} {T : Fin n → Fin n → ℝ}

lemma closed (T : Fin n → Fin n → ℝ) {x : Fin n → E}
    (h : ∀ i, x i ∈ U) (i : Fin n) : act T x i ∈ U :=
  U.sum_mem (fun j _ => U.smul_mem _ (h j))

lemma near (A B : E → ℝ) (θ s : ℝ) {x : E}
    (h : ∃ y ∈ U, ∃ z ∈ V, y+z = x)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ y z, y ∈ U ∧ z ∈ V ∧ y+z = x ∧
      exp (-θ*s)*A y + exp ((1-θ)*s)*B z ≤ price U V A B θ x s + ε := by
  have hn : (offers U V A B θ x s).Nonempty := by
    obtain ⟨y,hy,z,hz,e⟩ := h
    exact ⟨_,y,hy,z,hz,e,rfl⟩
  obtain ⟨r,⟨y,hy,z,hz,e,rfl⟩,hr⟩ := exists_lt_of_csInf_lt hn (lt_add_of_pos_right _ hε)
  exact ⟨y,z,hy,hz,e,hr.le⟩

lemma less (ha : ∀ y ∈ U, 0 ≤ A y) (hb : ∀ z ∈ V, 0 ≤ B z)
    (θ s : ℝ) {x y z : E} (hy : y ∈ U) (hz : z ∈ V) (e : y + z = x) :
    price U V A B θ x s ≤ exp (-θ*s)*A y + exp ((1-θ)*s)*B z := by
  apply csInf_le _ (show _ ∈ offers U V A B θ x s from ⟨y,hy,z,hz,e,rfl⟩)
  use 0
  rintro _ ⟨u,hu,v,hv,_,rfl⟩
  exact add_nonneg (mul_nonneg (exp_pos _).le (ha u hu)) (mul_nonneg (exp_pos _).le (hb v hv))

lemma mix (w : Fin n → ℝ) (r q : ℝ) (x y : Fin n → ℝ) :
    (∑ i, w i * (r*x i + q*y i)) =
      r * ∑ i, w i * x i + q * ∑ i, w i * y i := by
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma shift (hu : ∀ y ∈ U, 0 ≤ A y) (hv : ∀ z ∈ V, 0 ≤ B z)
    (hdec : ∀ x ∈ W, ∃ y ∈ U, ∃ z ∈ V, y+z = x)
    (hw : ∀ i, 0 ≤ w i) (h1 : ∑ i, w i = 1)
    (hA : Test w T U A a) (hB : Test w T V B b)
    (x : Fin n → E) (hx : ∀ i, x i ∈ W) (θ s : ℝ) :
    (∑ i, w i * price U V A B θ (act T x i) s) ≤
    exp ((1-θ)*a+θ*b) * ∑ i, w i * price U V A B θ (x i) (s+(b-a)) := by
  let c := (1-θ)*a+θ*b
  let t := s+(b-a)
  refine le_of_forall_pos_le_add (fun ε hε => ?_)
  let δ := ε / exp c
  have hd : 0 < δ := div_pos hε (exp_pos c)
  choose y z hy hz he hnear using fun i => near A B θ t (hdec _ (hx i)) hd
  have same (i : Fin n) : act T y i + act T z i = act T x i := by
    unfold act
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => by rw [← smul_add, he])
  have e0 : exp (-θ*s) * exp a = exp c * exp (-θ*t) := by
    rw [← exp_add,← exp_add]
    unfold t c
    congr 1
    ring
  have e1 : exp ((1-θ)*s) * exp b = exp c * exp ((1-θ)*t) := by
    rw [← exp_add,← exp_add]
    unfold t c
    congr 1
    ring
  calc
    _ ≤ ∑ i, w i * (exp (-θ*s)*A (act T y i) + exp ((1-θ)*s)*B (act T z i)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
        (less hu hv θ s (closed T hy i) (closed T hz i) (same i)) (hw i)
    _ = _ := mix w _ _ (fun i => A (act T y i)) (fun i => B (act T z i))
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left (hA y hy) (exp_pos (-θ*s)).le)
      (mul_le_mul_of_nonneg_left (hB z hz) (exp_pos ((1-θ)*s)).le)
    _ = exp c * ∑ i, w i * (exp (-θ*t)*A (y i) + exp ((1-θ)*t)*B (z i)) := by
      rw [mix w _ _ (fun i => A (y i)) (fun i => B (z i)),← mul_assoc,← mul_assoc _ (exp b),
        e0,e1,mul_add (exp c),mul_assoc,mul_assoc]
    _ ≤ exp c * ∑ i, w i * (price U V A B θ (x i) t + δ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (hnear i) (hw i)) (exp_pos _).le
    _ = _ := by
      simp only [mul_add,Finset.sum_add_distrib,← Finset.sum_mul,h1,one_mul]
      unfold δ
      rw [mul_div_cancel₀ _ (exp_pos _).ne']


end OMAProof_mo_436256

open OMA.S_mo_436256 OMAProof_mo_436256 MeasureTheory Real
theorem OMA.solution : type_of% @OMA.S_mo_436256.main := by
  intro E _ _ U V W A B a b θ ha hb hdec hi n w T hw h1 hA hB x hx
  let c := (1-θ)*a+θ*b
  have hi₁ (i : Fin n) : Integrable (fun s => w i * price U V A B θ (act T x i) s) :=
    (hi _ (closed T hx i)).const_mul _
  have hi₂ (i : Fin n) :
      Integrable (fun s => w i * price U V A B θ (x i) (s+(b-a))) :=
    ((hi _ (hx i)).comp_add_right (b-a)).const_mul _
  have h := integral_mono (integrable_finsetSum Finset.univ (fun i _ => hi₁ i))
    ((integrable_finsetSum Finset.univ (fun i _ => hi₂ i)).const_mul (exp c))
    (fun s => shift ha hb hdec hw h1 hA hB x hx θ s)
  rw [integral_const_mul, integral_finsetSum _ (fun i _ => hi₁ i),
    integral_finsetSum _ (fun i _ => hi₂ i)] at h
  simp_rw [integral_const_mul, integral_add_right_eq_self] at h
  exact h
