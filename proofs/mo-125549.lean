import OMAStatements.S_mo_125549

open OMA.S_mo_125549

namespace OMA.P_mo_125549

abbrev C (R : Type) := R × R × R × R

def dot {R : Type} [CommRing R] (x w : C R) : R :=
  x.1 * w.2.2.1 + x.2.2.1 * w.1 + (x.2.1 * w.2.2.2 + x.2.2.2 * w.2.1)

def step {R : Type} [CommRing R] (e : R) (w x : C R) : C R :=
  (x.1 + e * dot x w * w.1, x.2.1 + e * dot x w * w.2.1,
   x.2.2.1 + e * dot x w * w.2.2.1, x.2.2.2 + e * dot x w * w.2.2.2)

def s : C ℤ := (1,1,1,0)
def t : C ℤ := (1,0,1,0)

def lift (x : C ℤ) : V ℝ :=
  (![↑x.1, ↑x.2.1], ![↑x.2.2.1, ↑x.2.2.2])

def red (x : C ℤ) : C (ZMod 3) :=
  (x.1, x.2.1, x.2.2.1, x.2.2.2)

lemma lift_mem (x : C ℤ) : lift x ∈ lattice := by
  refine ⟨(![x.1,x.2.1], ![x.2.2.1,x.2.2.2]), ?_⟩
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

lemma mem_lift {y : V ℝ} (h : y ∈ lattice) : ∃ x : C ℤ, lift x = y := by
  obtain ⟨z, rfl⟩ := h
  refine ⟨(z.1 0,z.1 1,z.2 0,z.2 1), ?_⟩
  apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

lemma lift_inj {x y : C ℤ} (h : lift x = lift y) : x = y := by
  have a := congrArg (fun z : V ℝ => z.1 0) h
  have b := congrArg (fun z : V ℝ => z.1 1) h
  have c := congrArg (fun z : V ℝ => z.2 0) h
  have d := congrArg (fun z : V ℝ => z.2 1) h
  change (x.1 : ℝ) = (y.1 : ℝ) at a
  change (x.2.1 : ℝ) = (y.2.1 : ℝ) at b
  change (x.2.2.1 : ℝ) = (y.2.2.1 : ℝ) at c
  change (x.2.2.2 : ℝ) = (y.2.2.2 : ℝ) at d
  exact Prod.ext (by exact_mod_cast a) (Prod.ext (by exact_mod_cast b)
    (Prod.ext (by exact_mod_cast c) (by exact_mod_cast d)))

lemma form_lift (x w : C ℤ) : form (lift x) (lift w) = ((dot x w : ℤ) : ℝ) := by
  simp [form, lift, Fin.sum_univ_two, dot] <;> push_cast <;> ring

lemma reflect_pos (x w : C ℤ) (h : form (lift w) (lift w) = 2) :
    reflect (lift w) (lift x) = lift (step (-1) w x) := by
  rw [reflect, h, form_lift]
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [lift, step, sub_eq_add_neg] <;> push_cast <;> ring

lemma reflect_neg (x w : C ℤ) (h : form (lift w) (lift w) = -2) :
    reflect (lift w) (lift x) = lift (step 1 w x) := by
  rw [reflect, h, form_lift]
  apply Prod.ext <;> funext i <;> fin_cases i <;>
    simp [lift, step, sub_eq_add_neg] <;> push_cast <;> ring

lemma s_pos : form (lift s) (lift s) = 2 := by
  norm_num [form_lift, dot, s]

lemma t_pos : form (lift t) (lift t) = 2 := by
  norm_num [form_lift, dot, t]

lemma ss (x : C ℤ) : step (-1) s (step (-1) s x) = x := by
  rcases x with ⟨a,b,c,d⟩
  simp [step, dot, s, Prod.mk.injEq] <;> ring_nf <;> simp

lemma tt (x : C ℤ) : step (-1) t (step (-1) t x) = x := by
  rcases x with ⟨a,b,c,d⟩
  simp [step, dot, t, Prod.mk.injEq] <;> ring_nf <;> simp

def good (x : C (ZMod 3)) : Prop :=
  x.1 * x.2.2.1 + x.2.1 * x.2.2.2 = 1 ∧
    (x.1 + x.2.2.1 = 0 ∨ x = (1,0,1,0) ∨ x = (2,0,2,0))

instance (x : C (ZMod 3)) : Decidable (good x) := by
  unfold good
  infer_instance

set_option maxHeartbeats 4000000 in
lemma good_step : ∀ w x : C (ZMod 3),
    dot w w = -2 → good x → good (step 1 w x) := by
  decide +kernel

lemma step_red (w x : C ℤ) : red (step 1 w x) = step 1 (red w) (red x) := by
  simp [step, red, dot]

lemma neg_red (w : C ℤ) (h : form (lift w) (lift w) = -2) :
    dot (red w) (red w) = -2 := by
  rw [form_lift] at h
  have hi : dot w w = -2 := by exact_mod_cast h
  have hc := congrArg (fun z : ℤ => (z : ZMod 3)) hi
  simpa [dot, red] using hc

lemma invariant (ws : List (V ℝ))
    (h : ∀ w ∈ ws, w ∈ lattice ∧ form w w = -2) :
    ∃ x : C ℤ, action ws (lift t) = lift x ∧ good (red x) := by
  induction ws with
  | nil => exact ⟨t, rfl, by decide⟩
  | cons w ws ih =>
    obtain ⟨x, hx, hg⟩ := ih (fun u hu => h u (List.mem_cons_of_mem w hu))
    obtain ⟨hw, hn⟩ := h w (List.mem_cons_self)
    obtain ⟨v, rfl⟩ := mem_lift hw
    refine ⟨step 1 v x, ?_, ?_⟩
    · change reflect (lift v) (action ws (lift t)) = _
      rw [hx, reflect_neg x v hn]
    · rw [step_red]
      exact good_step _ _ (neg_red v hn) hg

end OMA.P_mo_125549

open OMA.P_mo_125549

theorem OMA.solution : type_of% @OMA.S_mo_125549.main := by
  refine ⟨lift s, lift t, lift_mem s, lift_mem t, s_pos, t_pos, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨x, rfl⟩ := mem_lift hz
      change reflect (lift s) (reflect (lift t) (lift x)) ∈ lattice
      rw [reflect_pos x t t_pos, reflect_pos _ s s_pos]
      exact lift_mem _
    · intro hy
      obtain ⟨x, rfl⟩ := mem_lift hy
      refine ⟨lift (step (-1) t (step (-1) s x)), lift_mem _, ?_⟩
      change reflect (lift s) (reflect (lift t) (lift (step (-1) t (step (-1) s x)))) = lift x
      rw [reflect_pos _ t t_pos, tt, reflect_pos _ s s_pos, ss]
  · rintro ⟨ws, hw, he⟩
    obtain ⟨x, hx, hg⟩ := invariant ws hw
    rw [he] at hx
    change reflect (lift s) (reflect (lift t) (lift t)) = lift x at hx
    rw [reflect_pos t t t_pos, reflect_pos _ s s_pos] at hx
    have hx' := lift_inj hx
    rw [← hx'] at hg
    exact (by decide : ¬ good (red (step (-1) s (step (-1) t t)))) hg
