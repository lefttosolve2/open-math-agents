import OMAStatements.S_mo_489776
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_489776 Real
namespace ForcedWaves
lemma constant (f : ℝ → ℝ) (h : ∀ t, HasDerivAt f 0 t) (t : ℝ) : f t = f 0 :=
  is_const_of_deriv_eq_zero (fun t => (h t).differentiableAt) (fun t => (h t).deriv) t 0

lemma both (f : ℝ → ℝ → ℝ) (h : ∀ t s, HasDerivAt (fun r => f r s) 0 t ∧
    HasDerivAt (f t) 0 s) (t s : ℝ) : f t s = f 0 0 :=
  (constant (f t) (fun s => (h t s).2) s).trans
    (constant (fun r => f r 0) (fun r => (h r 0).1) t)

-- Rotate back by k t. Both transformed coordinates have zero derivative.
lemma oscillator (x y : ℝ → ℝ) (k : ℝ)
    (hx : ∀ t, HasDerivAt x (-k * y t) t)
    (hy : ∀ t, HasDerivAt y (k * x t) t) (t : ℝ) :
    x t = x 0 * cos (k*t) - y 0 * sin (k*t) ∧
    y t = x 0 * sin (k*t) + y 0 * cos (k*t) := by
  have d (r : ℝ) : HasDerivAt (fun v : ℝ => k*v) k r := by
    simpa using (hasDerivAt_id' r).const_mul k
  have h₁ := constant (fun r => x r * cos (k*r) + y r * sin (k*r)) (by
    intro r
    convert ((hx r).mul (d r).cos).add ((hy r).mul (d r).sin) using 1 <;> first | rfl | ring) t
  have h₂ := constant (fun r => y r * cos (k*r) - x r * sin (k*r)) (by
    intro r
    convert ((hy r).mul (d r).cos).sub ((hx r).mul (d r).sin) using 1 <;> first | rfl | ring) t
  simp only [mul_zero, cos_zero, sin_zero, mul_one, add_zero, sub_zero] at h₁ h₂
  rw [← h₁, ← h₂]
  constructor <;> nlinarith only [congrArg (fun z : ℝ => x t * z) (sin_sq_add_cos_sq (k*t)),
    congrArg (fun z : ℝ => y t * z) (sin_sq_add_cos_sq (k*t))]


noncomputable section

def wave (j : ℕ) (k z : ℝ) : Fields where
  a := fun _ _ => δ j
  u := fun _ _ => k
  v := fun _ _ => δ j * k
  z := fun _ _ => z
  x := fun t s => cos (k*t+s) - 1
  y := fun t s => sin (k*t+s)

lemma wave_good {j : ℕ} (k : ℤ) (z : ℝ) (hz : z^2 + (δ j * k)^2 = 1) :
    Good j (wave j k z) := by
  refine ⟨by simp [wave], by simp [wave], by simp [wave, sin_int_mul_pi], ?_⟩
  intro t s
  refine ⟨rfl,rfl,hz,hasDerivAt_const _ _, hasDerivAt_const _ _,
    hasDerivAt_const _ _, hasDerivAt_const _ _, ?_, ?_, ?_, ?_⟩
  · have h := ((((hasDerivAt_id' t).const_mul (k:ℝ)).add_const s).cos).sub_const 1
    simpa [wave, mul_comm] using h
  · have h := (((hasDerivAt_id' t).const_mul (k:ℝ)).add_const s).sin
    simpa [wave, mul_comm] using h
  · have h := (((hasDerivAt_id' s).const_add ((k:ℝ)*t)).cos).sub_const 1
    simpa [wave] using h
  · have h := ((hasDerivAt_id' s).const_add ((k:ℝ)*t)).sin
    simpa [wave] using h

-- Determine the field first along s = 0, then along every spatial line.
lemma describe {j : ℕ} {f : Fields} (h : Good j f) :
    ∃ k : ℤ, ∃ z : ℝ, f = wave j k z ∧ z^2 + (δ j * k)^2 = 1 := by
  obtain ⟨h₀,h₁,hπ,F⟩ := h
  have hu := both f.u (fun t s => ⟨(F t s).2.2.2.1, (F t s).2.2.2.2.1⟩)
  have hz := both f.z (fun t s => ⟨(F t s).2.2.2.2.2.1, (F t s).2.2.2.2.2.2.1⟩)
  have hv (t s : ℝ) : f.v t s = δ j * f.u 0 0 := by
    rw [(F t s).2.1,(F t s).1,hu t s]
  have first (t : ℝ) : f.x t 0 + 1 = cos (f.u 0 0*t) ∧ f.y t 0 = sin (f.u 0 0*t) := by
    have ox (r : ℝ) := ((F r 0).2.2.2.2.2.2.2.1).add_const 1
    have oy (r : ℝ) := (F r 0).2.2.2.2.2.2.2.2.1
    simp_rw [hu] at ox oy
    simpa [h₀,h₁] using oscillator (fun r => f.x r 0 + 1) (fun r => f.y r 0) (f.u 0 0) ox oy t
  rw [(first π).2] at hπ
  obtain ⟨k,hk⟩ := sin_eq_zero_iff.mp hπ
  have u : f.u 0 0 = (k:ℝ) := (mul_right_cancel₀ pi_ne_zero hk).symm
  have full (t s : ℝ) :
      f.x t s + 1 = cos ((k:ℝ)*t+s) ∧ f.y t s = sin ((k:ℝ)*t+s) := by
    have ox (r : ℝ) := ((F t r).2.2.2.2.2.2.2.2.2.1).add_const 1
    have oy (r : ℝ) := (F t r).2.2.2.2.2.2.2.2.2.2
    have rot := oscillator (fun r => f.x t r + 1) (f.y t) 1
      (by simpa using ox) (by simpa using oy) s
    rw [cos_add, sin_add]
    simp only [one_mul, (first t).1, (first t).2, u] at rot
    exact ⟨rot.1, rot.2.trans (add_comm _ _)⟩
  refine ⟨k, f.z 0 0, ?_, ?_⟩
  · have ea : f.a = (wave j k (f.z 0 0)).a := funext fun t => funext fun s => (F t s).1
    have eu : f.u = (wave j k (f.z 0 0)).u := funext fun t => funext fun s => (hu t s).trans u
    have ev : f.v = (wave j k (f.z 0 0)).v := funext fun t => funext fun s =>
      (hv t s).trans (congrArg (fun r => δ j * r) u)
    have ez : f.z = (wave j k (f.z 0 0)).z := funext fun t => funext fun s => hz t s
    have ex : f.x = (wave j k (f.z 0 0)).x := funext fun t => funext fun s =>
      eq_sub_of_add_eq (full t s).1
    have ey : f.y = (wave j k (f.z 0 0)).y := funext fun t => funext fun s => (full t s).2
    exact (show ∀ a b : Fields, a.a = b.a → a.u = b.u → a.v = b.v → a.z = b.z →
      a.x = b.x → a.y = b.y → a = b from by rintro ⟨⟩ ⟨⟩; simp +contextual) _ _ ea eu ev ez ex ey
  · rw [← u, ← hv 0 0]
    exact (F 0 0).2.2.1

abbrev Mode (j : ℕ) := ↥(Finset.Icc (-(j:ℤ)) j)

-- The half-integral cutoff keeps the two choices of z distinct.
lemma small {j : ℕ} (k : Mode j) : (δ j * (k.val:ℝ))^2 < 1 := by
  have h := Finset.mem_Icc.mp k.property
  have l : -(j:ℝ) ≤ (k.val:ℝ) := by exact_mod_cast h.1
  have r : (k.val:ℝ) ≤ j := by exact_mod_cast h.2
  have hpos : 0 < (j:ℝ)+1/2 := by positivity
  have lt : |(k.val:ℝ)| < (j:ℝ)+1/2 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have b : |δ j * (k.val:ℝ)| < 1 := by
    rw [δ, one_div, inv_mul_eq_div, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos, one_mul]
    exact lt
  nlinarith [abs_nonneg (δ j * (k.val:ℝ)), sq_abs (δ j * (k.val:ℝ))]

lemma cutoff {j : ℕ} {k : ℤ} {z : ℝ} (h : z^2 + (δ j * k)^2 = 1) :
    k ∈ Finset.Icc (-(j:ℤ)) j := by
  have hp : 0 < (j:ℝ)+1/2 := by positivity
  have b := abs_le_of_sq_le_sq (show (δ j * k)^2 ≤ (1:ℝ)^2 from by nlinarith [sq_nonneg z])
    (by norm_num)
  rw [δ, one_div, inv_mul_eq_div, abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul] at b
  obtain ⟨h₁,h₂⟩ := abs_le.mp b
  have l : -(j:ℤ) - 1 < k := by exact_mod_cast (show -(j:ℝ) - 1 < k by linarith)
  have r : k < (j:ℤ)+1 := by exact_mod_cast (show (k:ℝ) < (j:ℝ)+1 by linarith)
  rw [Finset.mem_Icc]
  omega

def amp {j : ℕ} (k : Mode j) : ℝ := √(1 - (δ j * k.val)^2)

def make (j : ℕ) (r : Mode j × Bool) : Solutions j :=
  ⟨wave j r.1.val (if r.2 then amp r.1 else -amp r.1), wave_good _ _ (by
    have h := sq_sqrt (sub_nonneg.mpr (small r.1).le)
    unfold amp
    split <;> linarith)⟩

lemma classify (j : ℕ) : Function.Bijective (make j) := by
  constructor
  · rintro ⟨k,b⟩ ⟨l,c⟩ h
    have he := congrArg (fun a : Solutions j => a.val.u 0 0) h
    change (k.val : ℝ) = l.val at he
    have e : k = l := Subtype.ext (by exact_mod_cast he)
    subst l
    have s := congrArg (fun a : Solutions j => a.val.z 0 0) h
    change (if b then amp k else -amp k) = (if c then amp k else -amp k) at s
    have hp : 0 < amp k := Real.sqrt_pos.2 (sub_pos.2 (small k))
    cases b <;> cases c <;> simp at s ⊢ <;> linarith
  · rintro ⟨f,hf⟩
    obtain ⟨k,z,e,h⟩ := describe hf
    let r : Mode j := ⟨k,cutoff h⟩
    have sq : z^2 = (amp r)^2 := by
      rw [amp, sq_sqrt (sub_nonneg.mpr (small r).le)]
      change z^2 = 1 - (δ j * k)^2
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp sq with u|u
    · refine ⟨(r,true), Subtype.ext ?_⟩
      change wave j k (amp r) = f
      rw [e,u]
    · refine ⟨(r,false), Subtype.ext ?_⟩
      change wave j k (-amp r) = f
      rw [e,u]

lemma count (j : ℕ) : Finite (Solutions j) ∧ Nat.card (Solutions j) = 2*(2*j+1) := by
  let e := Equiv.ofBijective (make j) (classify j)
  refine ⟨Finite.of_equiv _ e, ?_⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_bool]
  unfold Mode
  rw [Fintype.card_coe, Int.card_Icc]
  omega

-- The count is an affine function of the nonnegative random index.
lemma criterion (p : ℕ → ℝ) (J : ℕ → ℕ) (hp : HasSum p 1) :
    Summable (fun n => p n * Nat.card (Solutions (J n))) ↔
    Summable (fun n => p n * J n) := by
  have id (n : ℕ) : p n * (Nat.card (Solutions (J n)):ℝ) =
      4 * (p n * J n) + 2 * p n := by
    rw [(count _).2]; push_cast; ring
  have h := hp.summable.mul_left 2
  constructor
  · intro hg
    have a := (hg.sub h).mul_left (1/4)
    refine a.congr fun n => ?_
    change 1/4 * (p n * (Nat.card (Solutions (J n)) : ℝ) - 2 * p n) = _
    rw [id]; ring
  · intro hg
    exact ((hg.mul_left 4).add h).congr fun n => (id n).symm

end
end ForcedWaves

theorem OMA.solution : type_of% @OMA.S_mo_489776.main := by
  have hw : HasSum weight 1 := by
    have hw' : HasSum weight ((1/2:ℝ) * 2) := hasSum_geometric_two.mul_left (1/2 : ℝ)
    norm_num at hw'
    exact hw'
  refine ⟨?_, fun p J _ hp => ForcedWaves.criterion p J hp, fun n => ?_, hw, ?_⟩
  · intro j
    refine ⟨by unfold δ; positivity, ?_, ForcedWaves.count j⟩
    rw [δ, div_le_iff₀ (by positivity : (0:ℝ) < j + 1/2)]
    linarith [Nat.cast_nonneg (α := ℝ) j]
  · unfold weight
    positivity
  · intro h
    have hs := (ForcedWaves.criterion weight (fun n => 2^n) hw).mp h
    have hc : Summable (fun _ : ℕ => (1/2:ℝ)) := by
      refine hs.congr fun n => ?_
      dsimp [weight]
      push_cast
      rw [mul_assoc, ← mul_pow]
      norm_num
    exact (by norm_num : (1/2:ℝ) ≠ 0) ((summable_const_iff _).mp hc)



