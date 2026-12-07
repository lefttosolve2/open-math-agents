import OMAReductions.R_mo_113783_R2

-- Credit: @sunidhiashtekar.


namespace AlignedClassTranspositions

/-- The permutation carries one progression to another, keeping its integer parameter. -/
def ProgressionMap (f : Equiv.Perm ℤ) (x y d b : ℤ) (u v : ℕ) : Prop :=
  ∀ k : ℤ, f (x + d * b ^ u * k) = y + d * b ^ v * k

theorem progressionMap_inv {f : Equiv.Perm ℤ} {x y d b : ℤ} {u v : ℕ}
    (h : ProgressionMap f x y d b u v) : ProgressionMap f⁻¹ y x d b v u := by
  intro k
  apply f.injective
  simpa using (h k).symm

theorem progressionMap_refine {f : Equiv.Perm ℤ} {x y d b : ℤ} {u v : ℕ}
    (h : ProgressionMap f x y d b u v) (n : ℕ) :
    ProgressionMap f x y d b (u + n) (v + n) := by
  intro k
  simpa only [pow_add, mul_assoc] using h (b ^ n * k)

theorem progressionMap_comp {f g : Equiv.Perm ℤ} {x y z d b : ℤ} {u v w : ℕ}
    (hf : ProgressionMap f x y d b u v) (hg : ProgressionMap g y z d b v w) :
    ProgressionMap (g * f) x z d b u w := by
  intro k
  change g (f _) = _
  rw [hf k, hg k]

theorem progressionMap_comp_aligned {f g : Equiv.Perm ℤ} {x y z d b : ℤ}
    {u v q r : ℕ} (hf : ProgressionMap f x y d b u v)
    (hg : ProgressionMap g y z d b q r) :
    ProgressionMap (g * f) x z d b (u + (q - v)) (r + (v - q)) := by
  by_cases h : q ≤ v
  · have hv : q + (v - q) = v := by omega
    have hg' := progressionMap_refine hg (v - q)
    rw [hv] at hg'
    simpa only [Nat.sub_eq_zero_of_le h, Nat.add_zero] using progressionMap_comp hf hg'
  · have hv : v + (q - v) = q := by omega
    have hf' := progressionMap_refine hf (q - v)
    rw [hv] at hf'
    simpa only [Nat.sub_eq_zero_of_le (le_of_not_ge h), Nat.add_zero] using
      progressionMap_comp hf' hg

private theorem affine_parameter_of_finite_order {f : Equiv.Perm ℤ} {x s a c : ℤ}
    (hf : IsOfFinOrder f) (hs : 0 < s) (ha : 0 < a)
    (h : ∀ k : ℤ, f (x + s * k) = x + s * (c + a * k)) : c = 0 ∧ a = 1 := by
  let enc : ℤ → ℤ := fun k => x + s * k
  let act : ℤ → ℤ := fun k => c + a * k
  have henc : Function.Injective enc := by
    intro i j hij
    change x + s * i = x + s * j at hij
    apply mul_left_cancel₀ hs.ne'
    exact add_left_cancel hij
  have hsemi : Function.Semiconj enc act (f : ℤ → ℤ) := fun k => (h k).symm
  have hmono : StrictMono act := by
    intro i j hij
    dsimp [act]
    linarith [mul_lt_mul_of_pos_left hij ha]
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  have hret (k : ℤ) : act^[n] k = k := henc (by
    simpa only [← Equiv.Perm.coe_pow, hpow, Equiv.Perm.one_apply] using hsemi.iterate_right n k)
  have heq (k : ℤ) : act k = k := by
    have key := Function.Commute.iterate_pos_eq_iff_map_eq (f := act) (g := id) (x := k)
      (fun _ => rfl) hmono.monotone strictMono_id hn
    exact key.mp (by simpa using hret k)
  have hc : c = 0 := by simpa [act] using heq 0
  exact ⟨hc, by simpa [act, hc] using heq 1⟩

theorem finite_order_aligned_progression {f : Equiv.Perm ℤ} {x y d b c : ℤ} {u v : ℕ}
    (hf : IsOfFinOrder f) (hd : 0 < d) (hb : 1 < b)
    (h : ProgressionMap f x y d b u v)
    (hxy : y = x + d * b ^ min u v * c) : x = y ∧ u = v := by
  have hb₀ : 0 < b := by omega
  have forward {f : Equiv.Perm ℤ} {x y c : ℤ} {u v : ℕ}
      (hf : IsOfFinOrder f) (huv : u ≤ v) (h : ProgressionMap f x y d b u v)
      (hxy : y = x + d * b ^ u * c) : x = y ∧ u = v := by
    have hv : v = u + (v - u) := by omega
    have hpow : b ^ v = b ^ u * b ^ (v - u) := (congrArg (b ^ ·) hv).trans (pow_add _ _ _)
    have he : ∀ k : ℤ, f (x + d * b ^ u * k) = x + d * b ^ u * (c + b ^ (v - u) * k) := by
      intro k
      rw [h k, hxy, hpow]
      ring
    obtain ⟨hc, hp⟩ := affine_parameter_of_finite_order hf
      (mul_pos hd (pow_pos hb₀ _)) (pow_pos hb₀ _) he
    have hdiff : v - u = 0 := (pow_right_injective₀ hb₀ (ne_of_gt hb)) (by simpa using hp)
    exact ⟨by simpa [hc] using hxy.symm, by omega⟩
  by_cases huv : u ≤ v
  · exact forward hf huv h (by simpa [min_eq_left huv] using hxy)
  · have hvu : v ≤ u := le_of_not_ge huv
    have hrev : x = y + d * b ^ v * (-c) := by
      rw [hxy, min_eq_right hvu]
      ring
    obtain ⟨h1, h2⟩ := forward (isOfFinOrder_inv_iff.mpr hf) hvu (progressionMap_inv h) hrev
    exact ⟨h1.symm, h2.symm⟩

/-- A walk of active progression moves and its net exponent of dilation. -/
inductive AlignedWalk (d b : ℤ) : ℤ → ℤ → Equiv.Perm ℤ → ℤ → Prop
  | nil (x : ℤ) : AlignedWalk d b x x 1 0
  | cons {x y z : ℤ} {f g : Equiv.Perm ℤ} {u v : ℕ} {h : ℤ}
      (step : ProgressionMap f x y d b u v) (tail : AlignedWalk d b y z g h) :
      AlignedWalk d b x z (g * f) ((v : ℤ) - u + h)

theorem AlignedWalk.progression {d b x y h : ℤ} {f : Equiv.Perm ℤ}
    (w : AlignedWalk d b x y f h) :
    ∃ u v : ℕ, ProgressionMap f x y d b u v ∧ (v : ℤ) - u = h := by
  induction w with
  | nil x => exact ⟨0, 0, by intro k; rfl, by norm_num⟩
  | @cons x y z f g u v h hstep _ ih =>
    obtain ⟨q, r, htail, hheight⟩ := ih
    exact ⟨u + (q - v), r + (v - q), progressionMap_comp_aligned hstep htail, by omega⟩

theorem AlignedWalk.closed_height {d b x h : ℤ} {f : Equiv.Perm ℤ}
    (w : AlignedWalk d b x x f h) (hf : IsOfFinOrder f) (hd : 0 < d) (hb : 1 < b) : h = 0 := by
  obtain ⟨u, v, hprog, hheight⟩ := w.progression
  have huv := (finite_order_aligned_progression hf hd hb hprog (c := 0) (by simp)).2
  omega

theorem AlignedWalk.trans {d b x y z i j : ℤ} {f g : Equiv.Perm ℤ}
    (w : AlignedWalk d b x y f i) (v : AlignedWalk d b y z g j) :
    AlignedWalk d b x z (g * f) (i + j) := by
  induction w generalizing z g j with
  | nil x => simpa using v
  | cons hstep _ ih =>
    simpa only [mul_assoc, add_assoc] using AlignedWalk.cons hstep (ih v)

theorem AlignedWalk.reverse {d b x y h : ℤ} {f : Equiv.Perm ℤ}
    (w : AlignedWalk d b x y f h) : AlignedWalk d b y x f⁻¹ (-h) := by
  induction w with
  | nil x => simpa using AlignedWalk.nil (d := d) (b := b) x
  | @cons x y z f g u v h hstep _ ih =>
    have hback : AlignedWalk d b y x f⁻¹ ((u : ℤ) - v) := by
      simpa using AlignedWalk.cons (progressionMap_inv hstep) (AlignedWalk.nil (d := d) (b := b) x)
    have key := ih.trans hback
    convert key using 1
    · simp
    · omega

theorem AlignedWalk.height_eq {d b x y i j : ℤ} {f g : Equiv.Perm ℤ}
    (u : AlignedWalk d b x y f i) (v : AlignedWalk d b x y g j)
    (hf : IsOfFinOrder (g⁻¹ * f)) (hd : 0 < d) (hb : 1 < b) : i = j := by
  have he := (u.trans v.reverse).closed_height hf hd hb
  omega

/-- A walk that transports the given starting progression at every step. -/
inductive BudgetedWalk (d b : ℤ) : ℤ → ℤ → ℕ → ℕ → Equiv.Perm ℤ → Prop
  | nil (x : ℤ) (k : ℕ) : BudgetedWalk d b x x k k 1
  | cons {x y z : ℤ} {f g : Equiv.Perm ℤ} {u v k l : ℕ}
      (step : ProgressionMap f x y d b u v) (hk : u ≤ k)
      (tail : BudgetedWalk d b y z (v + (k - u)) l g) :
      BudgetedWalk d b x z k l (g * f)

theorem BudgetedWalk.progression {d b x y : ℤ} {u v : ℕ} {f : Equiv.Perm ℤ}
    (w : BudgetedWalk d b x y u v f) : ProgressionMap f x y d b u v := by
  induction w with
  | nil x k => intro i; rfl
  | @cons x y z f g u v k l h hu _ ih =>
    have href := progressionMap_refine h (k - u)
    have hsum : u + (k - u) = k := by omega
    rw [hsum] at href
    exact progressionMap_comp href ih

theorem BudgetedWalk.eq_of_return_to_start_progression {d b x y a : ℤ} {u v : ℕ}
    {f : Equiv.Perm ℤ} (w : BudgetedWalk d b x y u v f) (hf : IsOfFinOrder f)
    (hd : 0 < d) (hb : 1 < b) (ha : y = x + d * b ^ u * a) : x = y := by
  have he : y = x + d * b ^ min u v * (b ^ (u - min u v) * a) := by
    have hs : min u v + (u - min u v) = u := by omega
    have hp : b ^ u = b ^ min u v * b ^ (u - min u v) := by rw [← pow_add, hs]
    rw [ha, hp]
    ring
  exact (finite_order_aligned_progression hf hd hb w.progression he).1

end AlignedClassTranspositions


namespace AlignedClassTranspositions

/-- A class transposition presented with two aligned progression moduli. -/
structure SwapData (d b : ℤ) (f : Equiv.Perm ℤ) where
  left : ℤ
  right : ℤ
  leftPower : ℕ
  rightPower : ℕ
  forward : ProgressionMap f left right d b leftPower rightPower
  backward : ProgressionMap f right left d b rightPower leftPower
  fixed : ∀ x : ℤ, (¬ ∃ k : ℤ, x = left + d * b ^ leftPower * k) →
    (¬ ∃ k : ℤ, x = right + d * b ^ rightPower * k) → f x = x
  disjoint : ∀ k l : ℤ, left + d * b ^ leftPower * k ≠ right + d * b ^ rightPower * l

variable {d b : ℤ} {f : Equiv.Perm ℤ}

theorem ProgressionMap.recenter {x y : ℤ} {u v : ℕ} (h : ProgressionMap f x y d b u v)
    (n : ℤ) : ProgressionMap f (x + d * b ^ u * n) (y + d * b ^ v * n) d b u v := by
  intro k
  have hs : x + d * b ^ u * n + d * b ^ u * k = x + d * b ^ u * (n + k) := by ring
  rw [hs, h (n + k)]
  ring

theorem SwapData.square (a : SwapData d b f) : f * f = 1 := by
  ext x
  change f (f x) = x
  by_cases hl : ∃ k : ℤ, x = a.left + d * b ^ a.leftPower * k
  · obtain ⟨k, rfl⟩ := hl
    rw [a.forward k, a.backward k]
  by_cases hr : ∃ k : ℤ, x = a.right + d * b ^ a.rightPower * k
  · obtain ⟨k, rfl⟩ := hr
    rw [a.backward k, a.forward k]
  rw [a.fixed x hl hr]
  exact a.fixed x hl hr

theorem SwapData.inverse (a : SwapData d b f) : f⁻¹ = f := by
  exact inv_eq_of_mul_eq_one_right a.square

theorem SwapData.left_step (a : SwapData d b f) (k : ℤ) :
    ProgressionMap f (a.left + d * b ^ a.leftPower * k)
      (a.right + d * b ^ a.rightPower * k) d b a.leftPower a.rightPower :=
  a.forward.recenter k

theorem SwapData.right_step (a : SwapData d b f) (k : ℤ) :
    ProgressionMap f (a.right + d * b ^ a.rightPower * k)
      (a.left + d * b ^ a.leftPower * k) d b a.rightPower a.leftPower :=
  a.backward.recenter k

/-- A single active colored edge, with an explicit source and target exponent. -/
inductive ActiveEdge (a : SwapData d b f) : ℤ → ℤ → ℕ → ℕ → Prop
  | left (k : ℤ) : ActiveEdge a (a.left + d * b ^ a.leftPower * k)
      (a.right + d * b ^ a.rightPower * k) a.leftPower a.rightPower
  | right (k : ℤ) : ActiveEdge a (a.right + d * b ^ a.rightPower * k)
      (a.left + d * b ^ a.leftPower * k) a.rightPower a.leftPower

theorem ActiveEdge.progression {a : SwapData d b f} {x y : ℤ} {u v : ℕ}
    (h : ActiveEdge a x y u v) : ProgressionMap f x y d b u v := by
  cases h with
  | left k => exact a.left_step k
  | right k => exact a.right_step k

theorem ActiveEdge.apply_eq {a : SwapData d b f} {x y : ℤ} {u v : ℕ}
    (h : ActiveEdge a x y u v) : f x = y := by
  simpa using h.progression 0

theorem ActiveEdge.ne {a : SwapData d b f} {x y : ℤ} {u v : ℕ}
    (h : ActiveEdge a x y u v) : x ≠ y := by
  cases h with
  | left k => exact a.disjoint k k
  | right k => exact (a.disjoint k k).symm

theorem ActiveEdge.input_power {a : SwapData d b f} {x y : ℤ} {u v : ℕ}
    (h : ActiveEdge a x y u v) : u = a.leftPower ∨ u = a.rightPower := by
  cases h <;> simp

theorem ActiveEdge.reverse {a : SwapData d b f} {x y : ℤ} {u v : ℕ}
    (h : ActiveEdge a x y u v) : ActiveEdge a y x v u := by
  cases h with
  | left k => exact ActiveEdge.right k
  | right k => exact ActiveEdge.left k

theorem SwapData.step_or_fixed (a : SwapData d b f) (x : ℤ) :
    (∃ u v : ℕ, ActiveEdge a x (f x) u v) ∨ f x = x := by
  by_cases hl : ∃ k : ℤ, x = a.left + d * b ^ a.leftPower * k
  · obtain ⟨k, rfl⟩ := hl
    rw [a.forward k]
    exact Or.inl ⟨_, _, ActiveEdge.left k⟩
  by_cases hr : ∃ k : ℤ, x = a.right + d * b ^ a.rightPower * k
  · obtain ⟨k, rfl⟩ := hr
    rw [a.backward k]
    exact Or.inl ⟨_, _, ActiveEdge.right k⟩
  exact Or.inr (a.fixed x hl hr)

/-- For two edges of one swap, one endpoint of the second lies in the input class of the first. -/
theorem ActiveEdge.other_meets_source {a : SwapData d b f} {x y z w : ℤ}
    {u v u' v' : ℕ} (e : ActiveEdge a x y u v) (e' : ActiveEdge a z w u' v') :
    (∃ k : ℤ, z = x + d * b ^ u * k) ∨ (∃ k : ℤ, w = x + d * b ^ u * k) := by
  cases e <;> cases e'
  · rename_i i j
    exact Or.inl ⟨j - i, by ring⟩
  · rename_i i j
    exact Or.inr ⟨j - i, by ring⟩
  · rename_i i j
    exact Or.inr ⟨j - i, by ring⟩
  · rename_i i j
    exact Or.inl ⟨j - i, by ring⟩

section Labeled

variable {ι : Type} {g : ι → Equiv.Perm ℤ} (spec : ∀ i, SwapData d b (g i)) (A : Finset ι)

def generated : Subgroup (Equiv.Perm ℤ) := Subgroup.closure (g '' (A : Set ι))

theorem mem_generated {i : ι} (hi : i ∈ A) : g i ∈ generated (g := g) A :=
  Subgroup.subset_closure ⟨i, hi, rfl⟩

inductive ActiveWalk : ℤ → ℤ → Equiv.Perm ℤ → ℤ → Prop
  | nil (x : ℤ) : ActiveWalk x x 1 0
  | cons {i : ι} {x y z : ℤ} {f : Equiv.Perm ℤ} {u v : ℕ} {h : ℤ}
      (hi : i ∈ A) (step : ActiveEdge (spec i) x y u v) (tail : ActiveWalk y z f h) :
      ActiveWalk x z (f * g i) ((v : ℤ) - u + h)

variable {spec A}

theorem ActiveWalk.single {i : ι} {x y : ℤ} {u v : ℕ} (hi : i ∈ A)
    (h : ActiveEdge (spec i) x y u v) : ActiveWalk spec A x y (g i) ((v : ℤ) - u) := by
  simpa using ActiveWalk.cons hi h (ActiveWalk.nil (spec := spec) (A := A) y)

theorem ActiveWalk.aligned {x y h : ℤ} {f : Equiv.Perm ℤ} (w : ActiveWalk spec A x y f h) :
    AlignedWalk d b x y f h := by
  induction w with
  | nil x => exact AlignedWalk.nil x
  | cons _ h _ ih => exact AlignedWalk.cons h.progression ih

theorem ActiveWalk.mem {x y h : ℤ} {f : Equiv.Perm ℤ} (w : ActiveWalk spec A x y f h) :
    f ∈ generated (g := g) A := by
  induction w with
  | nil => exact one_mem _
  | cons hi _ _ ih => exact mul_mem ih (mem_generated A hi)

theorem ActiveWalk.apply_eq {x y h : ℤ} {f : Equiv.Perm ℤ} (w : ActiveWalk spec A x y f h) :
    f x = y := by
  obtain ⟨u, v, hp, _⟩ := w.aligned.progression
  simpa using hp 0

theorem ActiveWalk.trans {x y z i j : ℤ} {f F : Equiv.Perm ℤ}
    (w : ActiveWalk spec A x y f i) (v : ActiveWalk spec A y z F j) :
    ActiveWalk spec A x z (F * f) (i + j) := by
  induction w generalizing z F j with
  | nil x => simpa using v
  | cons hi hstep _ ih =>
    simpa only [mul_assoc, add_assoc] using ActiveWalk.cons hi hstep (ih v)

theorem ActiveWalk.reverse {x y h : ℤ} {f : Equiv.Perm ℤ} (w : ActiveWalk spec A x y f h) :
    ActiveWalk spec A y x f⁻¹ (-h) := by
  induction w with
  | nil x => simpa using ActiveWalk.nil (spec := spec) (A := A) x
  | @cons i x y z f u v h hi hstep _ ih =>
    have hback := ActiveWalk.single hi hstep.reverse (spec := spec)
    have key := ih.trans hback
    rw [mul_inv_rev, (spec i).inverse, show -((v : ℤ) - u + h) = -h + ((u : ℤ) - v) by omega]
    exact key

theorem exists_activeWalk {f : Equiv.Perm ℤ} (hf : f ∈ generated (g := g) A) (x : ℤ) :
    ∃ F h, ActiveWalk spec A x (f x) F h := by
  revert x
  refine Subgroup.closure_induction
    (p := fun f _ => ∀ x : ℤ, ∃ F h, ActiveWalk spec A x (f x) F h) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨i, hi, rfl⟩ x
    rcases (spec i).step_or_fixed x with ⟨u, v, he⟩ | he
    · exact ⟨g i, (v : ℤ) - u, ActiveWalk.single hi he⟩
    · rw [he]
      exact ⟨1, 0, ActiveWalk.nil x⟩
  · intro x
    exact ⟨1, 0, ActiveWalk.nil x⟩
  · intro f G _ _ ihf ihG x
    obtain ⟨F, i, hF⟩ := ihG x
    obtain ⟨G', j, hG⟩ := ihf (G x)
    exact ⟨G' * F, i + j, hF.trans hG⟩
  · intro f _ ih x
    obtain ⟨F, h, hp⟩ := ih (f⁻¹ x)
    rw [show f (f⁻¹ x) = x from f.apply_symm_apply x] at hp
    exact ⟨F⁻¹, -h, hp.reverse⟩

theorem ActiveWalk.budgeted {x y h M : ℤ} {f : Equiv.Perm ℤ}
    (w : ActiveWalk spec A x y f h) (P : ℤ → Prop) (H : ℤ → ℤ)
    (step : ∀ {i x y u v}, i ∈ A → P x → ActiveEdge (spec i) x y u v →
      P y ∧ H y = H x + (v : ℤ) - u ∧ (u : ℤ) ≤ M + H x)
    (hx : P x) {k l : ℕ} (hk : (k : ℤ) = M + H x) (hl : (l : ℤ) = M + H y) :
    BudgetedWalk d b x y k l f := by
  induction w generalizing k with
  | nil x =>
    have he : k = l := by omega
    subst l
    exact BudgetedWalk.nil x k
  | @cons i x y z f u v h hi he _ ih =>
    obtain ⟨hy, hchange, hbudget⟩ := step hi hx he
    have hku : u ≤ k := by omega
    have hk' : ((v + (k - u) : ℕ) : ℤ) = M + H y := by omega
    exact BudgetedWalk.cons he.progression hku (ih hy hk' hl)

/-- The orbit expressed as the image of evaluation at its starting point. -/
def points (S : Subgroup (Equiv.Perm ℤ)) (x : ℤ) : Set ℤ := {y | ∃ f ∈ S, f x = y}

theorem points_self (S : Subgroup (Equiv.Perm ℤ)) (x : ℤ) : x ∈ points S x :=
  ⟨1, one_mem _, rfl⟩

theorem points_finite (S : Subgroup (Equiv.Perm ℤ)) [Finite S] (x : ℤ) : (points S x).Finite := by
  convert Set.finite_range (fun f : S => (f : Equiv.Perm ℤ) x) using 1
  ext y
  constructor
  · rintro ⟨f, hf, rfl⟩
    exact ⟨⟨f, hf⟩, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨f, f.property, rfl⟩

theorem points_apply {S : Subgroup (Equiv.Perm ℤ)} {x y : ℤ} {f : Equiv.Perm ℤ}
    (hy : y ∈ points S x) (hf : f ∈ S) : f y ∈ points S x := by
  obtain ⟨F, hF, rfl⟩ := hy
  exact ⟨f * F, mul_mem hf hF, rfl⟩

theorem points_symm {S : Subgroup (Equiv.Perm ℤ)} {x y : ℤ}
    (hy : y ∈ points S x) : x ∈ points S y := by
  obtain ⟨f, hf, rfl⟩ := hy
  exact ⟨f⁻¹, inv_mem hf, by simp⟩

theorem points_trans {S : Subgroup (Equiv.Perm ℤ)} {x y z : ℤ}
    (hy : y ∈ points S x) (hz : z ∈ points S y) : z ∈ points S x := by
  obtain ⟨f, hf, rfl⟩ := hz
  exact points_apply hy hf

theorem points_eq {S : Subgroup (Equiv.Perm ℤ)} {x y : ℤ} (hy : y ∈ points S x) :
    points S x = points S y := by
  exact Set.Subset.antisymm (fun _ hz => points_trans (points_symm hy) hz)
    (fun _ hz => points_trans hy hz)

theorem subgroup_finite_order {S : Subgroup (Equiv.Perm ℤ)} [Finite S] {f : Equiv.Perm ℤ}
    (hf : f ∈ S) : IsOfFinOrder f := by
  obtain ⟨n, hn, hp⟩ := isOfFinOrder_iff_pow_eq_one.mp (isOfFinOrder_of_finite (⟨f, hf⟩ : S))
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by simpa using congrArg S.subtype hp⟩

theorem exists_walk_of_points {x y : ℤ} (hy : y ∈ points (generated (g := g) A) x) :
    ∃ f h, ActiveWalk spec A x y f h := by
  obtain ⟨f, hf, rfl⟩ := hy
  exact exists_activeWalk hf x

theorem exists_orbit_height [Finite (generated (g := g) A)] (hd : 0 < d) (hb : 1 < b) (base : ℤ) :
    ∃ H : ℤ → ℤ, ∀ {i x y u v}, i ∈ A → x ∈ points (generated (g := g) A) base →
      ActiveEdge (spec i) x y u v →
      y ∈ points (generated (g := g) A) base ∧ H y = H x + (v : ℤ) - u := by
  classical
  let O := points (generated (g := g) A) base
  have hwalk (x : O) : ∃ f h, ActiveWalk spec A base (x : ℤ) f h := exists_walk_of_points x.property
  choose f h hw using hwalk
  let H : ℤ → ℤ := fun x => if hx : x ∈ O then h ⟨x, hx⟩ else 0
  refine ⟨H, ?_⟩
  intro i x y u v hi hx he
  have hy : y ∈ O := he.apply_eq ▸ points_apply hx (mem_generated A hi)
  refine ⟨hy, ?_⟩
  have hnew := (hw ⟨x, hx⟩).trans (ActiveWalk.single hi he)
  have hf := subgroup_finite_order (mul_mem (inv_mem (hw ⟨y, hy⟩).mem) hnew.mem)
  have hv := hnew.aligned.height_eq (hw ⟨y, hy⟩).aligned hf hd hb
  have hx' : x ∈ O := hx
  simp only [H, dif_pos hx', dif_pos hy]
  omega

include spec in
/-- A nontrivial orbit has a generator that moves exactly two points of that orbit. -/
theorem exists_single_edge [Finite (generated (g := g) A)] (hd : 0 < d) (hb : 1 < b)
    (base : ℤ)
    (hm : ∃ i ∈ A, ∃ x ∈ points (generated (g := g) A) base, g i x ≠ x) :
    ∃ i ∈ A, ∃ x ∈ points (generated (g := g) A) base,
      g i x ≠ x ∧ ∀ z ∈ points (generated (g := g) A) base,
        g i z ≠ z → z = x ∨ z = g i x := by
  classical
  let S := generated (g := g) A
  let O := points S base
  obtain ⟨H, hH⟩ := exists_orbit_height (spec := spec) (A := A) hd hb base
  let E : Set (ι × ℤ × ℕ) := {p | p.1 ∈ A ∧ p.2.1 ∈ O ∧
    ∃ y v, ActiveEdge (spec p.1) p.2.1 y p.2.2 v}
  let powers : Finset ℕ := (A.image fun i => (spec i).leftPower) ∪
    (A.image fun i => (spec i).rightPower)
  have hfE : E.Finite := by
    refine (A.finite_toSet.prod ((points_finite S base).prod powers.finite_toSet)).subset ?_
    rintro ⟨i, x, u⟩ ⟨hi, hx, y, v, he⟩
    refine ⟨hi, hx, ?_⟩
    change u ∈ powers
    rcases he.input_power with hu | hu
    · change u = (spec i).leftPower at hu
      rw [hu]
      exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)
    · change u = (spec i).rightPower at hu
      rw [hu]
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi)
  have hnE : E.Nonempty := by
    obtain ⟨i, hi, x, hx, hmov⟩ := hm
    rcases (spec i).step_or_fixed x with ⟨u, v, he⟩ | he
    · exact ⟨(i, x, u), hi, hx, g i x, v, he⟩
    · exact (hmov he).elim
  let score : ι × ℤ × ℕ → ℤ := fun p => (p.2.2 : ℤ) - H p.2.1
  obtain ⟨⟨i, x, u⟩, ⟨hi, hx, y, v, he⟩, hmax⟩ := E.exists_max_image score hfE hnE
  let M := (u : ℤ) - H x
  have hstep {j z w p q} (hj : j ∈ A) (hz : z ∈ O) (he' : ActiveEdge (spec j) z w p q) :
      w ∈ O ∧ H w = H z + (q : ℤ) - p ∧ (p : ℤ) ≤ M + H z := by
    obtain ⟨hw, hc⟩ := hH hj hz he'
    have hm := hmax (j, z, p) ⟨hj, hz, w, q, he'⟩
    change (p : ℤ) - H z ≤ M at hm
    exact ⟨hw, hc, by omega⟩
  have hs {z : ℤ} (hz : z ∈ O) (hn : 0 ≤ M + H z)
      (hrel : ∃ k : ℤ, z = x + d * b ^ u * k) : x = z := by
    obtain ⟨k, hk⟩ := hrel
    have hz' : z ∈ points S x := (points_eq hx) ▸ hz
    obtain ⟨F, h, hw⟩ := exists_walk_of_points (spec := spec) hz'
    let l := (M + H z).toNat
    have hl : (l : ℤ) = M + H z := Int.toNat_of_nonneg hn
    have hxe : (u : ℤ) = M + H x := by dsimp [M]; omega
    have hbwalk := hw.budgeted (· ∈ O) H @hstep hx hxe hl
    exact hbwalk.eq_of_return_to_start_progression (subgroup_finite_order hw.mem) hd hb hk
  refine ⟨i, hi, x, hx, he.apply_eq.symm ▸ he.ne.symm, ?_⟩
  intro z hz hmove
  rcases (spec i).step_or_fixed z with ⟨p, q, he'⟩ | hfix
  · obtain ⟨hw, _, hp⟩ := hstep hi hz he'
    have hq := (hstep hi hw he'.reverse).2.2
    rcases he.other_meets_source he' with hstart | hend
    · exact Or.inl (hs hz (le_trans (Int.natCast_nonneg p) hp) hstart).symm
    · have hz' := hs hw (le_trans (Int.natCast_nonneg q) hq) hend
      exact Or.inr ((congrArg (g i) hz').trans he'.reverse.apply_eq).symm
  · exact (hmove hfix).elim

include spec in
theorem maps_generated (U : Set ℤ)
    (hm : ∀ i ∈ A, Set.MapsTo (g i) U U) {f : Equiv.Perm ℤ}
    (hf : f ∈ generated (g := g) A) : Set.MapsTo f U U := by
  have hpair : Set.MapsTo f U U ∧ Set.MapsTo (fun x => f⁻¹ x) U U := by
    refine Subgroup.closure_induction
      (p := fun (F : Equiv.Perm ℤ) _ => Set.MapsTo F U U ∧ Set.MapsTo (fun x => F⁻¹ x) U U)
      ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨hm i hi, by simpa [(spec i).inverse] using hm i hi⟩
    · exact ⟨fun _ hx => hx, fun _ hx => hx⟩
    · intro f F _ _ ⟨hf, hfi⟩ ⟨hF, hFi⟩
      refine ⟨hf.comp hF, ?_⟩
      rw [mul_inv_rev]
      intro z hz
      exact hFi (hfi hz)
    · intro f _ ⟨hf, hfi⟩
      exact ⟨hfi, by simpa using hf⟩
  exact hpair.1

include spec in
theorem points_subset_of_maps (U : Set ℤ) (hm : ∀ i ∈ A, Set.MapsTo (g i) U U)
    {x : ℤ} (hx : x ∈ U) : points (generated (g := g) A) x ⊆ U := by
  rintro _ ⟨f, hf, rfl⟩
  exact maps_generated (spec := spec) U hm hf hx

theorem generated_mono {A B : Finset ι} (h : A ⊆ B) :
    generated (g := g) A ≤ generated (g := g) B :=
  Subgroup.closure_mono (Set.image_mono (by exact_mod_cast h))

theorem points_mono {S T : Subgroup (Equiv.Perm ℤ)} (h : S ≤ T) (x : ℤ) :
    points S x ⊆ points T x := by
  rintro _ ⟨f, hf, rfl⟩
  exact ⟨f, h hf, rfl⟩

include spec in
theorem points_ncard_le [DecidableEq ι] (hd : 0 < d) (hb : 1 < b) (A : Finset ι) :
    ∀ base : ℤ, ∀ _ : Finite (generated (g := g) A),
      (points (generated (g := g) A) base).ncard ≤ 2 ^ A.card := by
  classical
  refine Finset.strongInductionOn A ?_
  intro A ih
  next =>
    intro base hfinite
    letI := hfinite
    let S := generated (g := g) A
    let O := points S base
    have hOfinite : O.Finite := points_finite S base
    by_cases hm : ∃ i ∈ A, ∃ x ∈ O, g i x ≠ x
    · obtain ⟨i, hi, x, hx, hmove, honly⟩ := exists_single_edge (spec := spec) hd hb base hm
      let A' := A.erase i
      let S' := generated (g := g) A'
      have hsub : S' ≤ S := generated_mono (Finset.erase_subset i A)
      letI hfinite' : Finite S' := Finite.of_injective (Subgroup.inclusion hsub)
        (Subgroup.inclusion_injective hsub)
      let U := points S' x ∪ points S' (g i x)
      have hy : g i x ∈ O := points_apply hx (mem_generated A hi)
      have hxU : x ∈ U := Or.inl (points_self _ _)
      have hyU : g i x ∈ U := Or.inr (points_self _ _)
      have hU : U ⊆ O := by
        rintro z (hz | hz)
        · exact points_trans hx (points_mono hsub x hz)
        · exact points_trans hy (points_mono hsub (g i x) hz)
      have hmaps (j : ι) (hj : j ∈ A) : Set.MapsTo (g j) U U := by
        intro z hz
        by_cases hj' : j = i
        · subst j
          by_cases hfix : g i z = z
          · exact hfix.symm ▸ hz
          · rcases honly z (hU hz) hfix with rfl | rfl
            · exact hyU
            · change (g i * g i) x ∈ U
              rw [(spec i).square]
              exact hxU
        · have hmem : g j ∈ S' := mem_generated A' (Finset.mem_erase.mpr ⟨hj', hj⟩)
          rcases hz with hz | hz
          · exact Or.inl (points_apply hz hmem)
          · exact Or.inr (points_apply hz hmem)
      have hOU : O ⊆ U := by
        rw [show O = points S x from points_eq hx]
        exact points_subset_of_maps (spec := spec) U hmaps hxU
      have hsmall : A' ⊂ A := Finset.erase_ssubset hi
      have hhx := ih A' hsmall x hfinite'
      have hhy := ih A' hsmall (g i x) hfinite'
      have hcard : A.card = A'.card + 1 := by
        dsimp [A']
        exact (Finset.card_erase_add_one hi).symm
      calc
        O.ncard ≤ U.ncard := Set.ncard_le_ncard hOU (hOfinite.subset hU)
        _ ≤ (points S' x).ncard + (points S' (g i x)).ncard := Set.ncard_union_le _ _
        _ ≤ 2 ^ A'.card + 2 ^ A'.card := add_le_add hhx hhy
        _ = 2 ^ A.card := by rw [hcard, pow_succ]; omega
    · have hmaps (i : ι) (hi : i ∈ A) : Set.MapsTo (g i) ({base} : Set ℤ) {base} := by
        intro z hz
        have he : z = base := Set.mem_singleton_iff.mp hz
        subst z
        exact Set.mem_singleton_iff.mpr (by
          by_contra hmove
          exact hm ⟨i, hi, base, points_self S base, hmove⟩)
      have hs : O ⊆ {base} := points_subset_of_maps (spec := spec) {base} hmaps (by simp)
      apply (Set.ncard_le_ncard hs (Set.finite_singleton _)).trans
      simpa using Nat.succ_le_of_lt (pow_pos (by decide : 0 < (2 : ℕ)) A.card)

end Labeled

end AlignedClassTranspositions


namespace AlignedClassTranspositions

private def triple (a b c : Equiv.Perm ℤ) : Fin 3 → Equiv.Perm ℤ := ![a, b, c]

private theorem generated_triple (a b c : Equiv.Perm ℤ) :
    generated (g := triple a b c) (Finset.univ : Finset (Fin 3)) =
      Subgroup.closure ({a, b, c} : Set (Equiv.Perm ℤ)) := by
  apply congrArg Subgroup.closure
  ext f
  constructor
  · rintro ⟨i, _, rfl⟩
    fin_cases i <;> simp [triple]
  · intro hf
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hf
    rcases hf with rfl | rfl | rfl
    · exact ⟨0, Finset.mem_univ _, rfl⟩
    · exact ⟨1, Finset.mem_univ _, rfl⟩
    · exact ⟨2, Finset.mem_univ _, rfl⟩

private theorem points_eq_mulAction_orbit (K : Subgroup (Equiv.Perm ℤ)) (x : ℤ) :
    points K x = MulAction.orbit K x := by
  ext y
  constructor
  · rintro ⟨f, hf, hy⟩
    exact ⟨⟨f, hf⟩, hy⟩
  · rintro ⟨f, hy⟩
    exact ⟨f, f.property, hy⟩

/-- A finite group generated by three aligned transpositions has integer orbits of size at most eight. -/
theorem aligned_triple_orbit (a b c : Equiv.Perm ℤ) (d base : ℤ) (hd : 0 < d) (hb : 1 < base)
    (ha : SwapData d base a) (hb' : SwapData d base b) (hc : SwapData d base c)
    (hfinite : Finite (Subgroup.closure ({a, b, c} : Set (Equiv.Perm ℤ)))) (x : ℤ) :
    Nat.card (MulAction.orbit (Subgroup.closure ({a, b, c} : Set (Equiv.Perm ℤ))) x) ≤ 8 := by
  let G := triple a b c
  let A : Finset (Fin 3) := Finset.univ
  have hspec : ∀ i : Fin 3, SwapData d base (G i) := by
    refine Fin.cases ?_ ?_
    · exact ha
    · refine Fin.cases ?_ ?_
      · exact hb'
      · intro i
        have hi : i = 0 := Subsingleton.elim _ _
        subst i
        exact hc
  have hK : generated (g := G) A = Subgroup.closure ({a, b, c} : Set (Equiv.Perm ℤ)) :=
    generated_triple a b c
  have hfinite' : Finite (generated (g := G) A) := hK.symm ▸ hfinite
  have h := points_ncard_le (spec := hspec) hd hb A x hfinite'
  rw [hK, points_eq_mulAction_orbit] at h
  simpa [Set.ncard, A] using h

end AlignedClassTranspositions

open AlignedClassTranspositions

/-- The sharp orbit bound follows by removing a generator that acts on a single pair. -/
theorem OMA.solution : OMA.R_mo_113783_R2.H1 := by
  intro a b c
  dsimp only
  intro hfinite hbase start
  obtain ⟨d, base, hd, hb, h⟩ := hbase
  have make (f : Equiv.Perm ℤ) (hf : f ∈ ({a, b, c} : Set (Equiv.Perm ℤ))) :
      Nonempty (SwapData d base f) := by
    obtain ⟨x, y, u, v, hdisjoint, hforward, hbackward, hfixed⟩ := h f hf
    exact ⟨⟨x, y, u, v, hforward, hbackward, hfixed, hdisjoint⟩⟩
  obtain ⟨ha⟩ := make a (by simp)
  obtain ⟨hb'⟩ := make b (by simp)
  obtain ⟨hc⟩ := make c (by simp)
  exact aligned_triple_orbit a b c d base hd hb ha hb' hc hfinite start
