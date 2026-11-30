import OMAStatements.S_mo_356098

-- Problem: Nimber $2^{2^k} - 1$ is a multiplicative generator of $[2^{2^k}]$?
-- Upstream: formal-conjectures statements/mo-356098.lean:0 (declaration OMA.S_mo_356098.main)
-- Credit: @julianibarz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.Nim356098
open OMA.S_mo_356098

/- Conway's rectangle rule and the ring laws -/

def IsMex (n : ℕ) (P : ℕ → Prop) : Prop :=
  (∀ z < n, P z) ∧ ¬ P n

theorem IsMex.unique {m n : ℕ} {P : ℕ → Prop}
    (hm : IsMex m P) (hn : IsMex n P) : m = n := by
  rcases lt_trichotomy m n with h | h | h
  · exact (hm.2 (hn.1 m h)).elim
  · exact h
  · exact (hn.2 (hm.1 n h)).elim

theorem mex_spec (s : Finset ℕ) : IsMex (mex s) (· ∈ s) := by
  classical
  have hn : {m : ℕ | m ∉ s}.Nonempty := by
    obtain ⟨n, hn⟩ := s.exists_notMem
    exact ⟨n, hn⟩
  constructor
  · intro z hz
    by_contra h
    exact (not_le_of_gt hz) (Nat.sInf_le h)
  · exact Nat.sInf_mem hn

theorem fuel_stable (n : ℕ) : ∀ a b f, a + b = n → n ≤ f →
    nimMulAux f a b = nimMul a b := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro a b f hab hf
    by_cases hn : n = 0
    · obtain rfl : a = 0 := by omega
      obtain rfl : b = 0 := by omega
      cases f <;> simp [nimMulAux, nimMul, mex]
    · have hn' : n = n - 1 + 1 := by omega
      have hf' : f = f - 1 + 1 := by omega
      unfold nimMul
      rw [hab, hf', hn', nimMulAux, nimMulAux]
      congr 1
      apply Finset.image_congr
      rintro ⟨x,y⟩ hp
      change (x,y) ∈ Finset.range a ×ˢ Finset.range b at hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      have h₁ : x + b < n := by omega
      have h₂ : a + y < n := by omega
      have h₃ : x + y < n := by omega
      simp only [ih _ h₁ x b _ rfl (by omega : x+b ≤ f-1),
        ih _ h₂ a y _ rfl (by omega : a+y ≤ f-1),
        ih _ h₃ x y _ rfl (by omega : x+y ≤ f-1),
        ih _ h₁ x b _ rfl (by omega : x+b ≤ n-1),
        ih _ h₂ a y _ rfl (by omega : a+y ≤ n-1),
        ih _ h₃ x y _ rfl (by omega : x+y ≤ n-1)]

noncomputable def rect (a b p q : ℕ) : ℕ := nimMul p b ^^^ nimMul a q ^^^ nimMul p q

theorem mul_spec (a b : ℕ) : IsMex (nimMul a b)
    (fun z => ∃ p < a, ∃ q < b, z = rect a b p q) := by
  classical
  by_cases hab : a + b = 0
  · obtain rfl : a = 0 := by omega
    obtain rfl : b = 0 := by omega
    simp [IsMex, nimMul, nimMulAux]
  · have hn : a+b = (a+b-1)+1 := by omega
    have he : nimMul a b = mex
        ((Finset.range a ×ˢ Finset.range b).image fun p => rect a b p.1 p.2) := by
      conv_lhs => rw [nimMul, hn, nimMulAux]
      congr 1
      apply Finset.image_congr
      rintro ⟨p,q⟩ hp
      change (p,q) ∈ Finset.range a ×ˢ Finset.range b at hp
      simp only [Finset.mem_product, Finset.mem_range] at hp
      exact congrArg₂ Nat.xor
        (congrArg₂ Nat.xor (fuel_stable _ _ _ _ rfl (by omega))
          (fuel_stable _ _ _ _ rfl (by omega))) (fuel_stable _ _ _ _ rfl (by omega))
    rw [he]
    convert mex_spec ((Finset.range a ×ˢ Finset.range b).image fun p => rect a b p.1 p.2) using 1
    funext z
    apply propext
    simp [Finset.mem_image, and_assoc, eq_comm, exists_and_left]

theorem rect_ne {a b p q : ℕ} (hp : p ≠ a) (hq : q ≠ b) :
    nimMul a b ≠ rect a b p q := by
  have h (a b p q : ℕ) (hp : p < a) (hq : q < b) :
      nimMul a b ≠ rect a b p q :=
    fun e => (mul_spec a b).2 ⟨p, hp, q, hq, e⟩
  intro he
  have hx : nimMul a b ^^^ nimMul p b ^^^ nimMul a q ^^^ nimMul p q = 0 := by
    rw [he]
    simp only [rect, Nat.xor_assoc, Nat.xor_comm, Nat.xor_left_comm, Nat.xor_self, Nat.zero_xor]
  have h' (a b c d : ℕ) (hh : a ^^^ b ^^^ c ^^^ d = 0) : a = b ^^^ c ^^^ d := by
    apply Nat.xor_eq_zero_iff.mp
    simpa only [Nat.xor_assoc] using hh
  rcases hp.lt_or_gt with hp | hp <;> rcases hq.lt_or_gt with hq | hq
  · exact h a b p q hp hq he
  · apply h a q p b hp hq
    apply h'
    simpa only [Nat.xor_assoc, Nat.xor_comm, Nat.xor_left_comm] using hx
  · apply h p b a q hp hq
    apply h'
    simpa only [Nat.xor_assoc, Nat.xor_comm, Nat.xor_left_comm] using hx
  · apply h p q a b hp hq
    apply h'
    simpa only [Nat.xor_assoc, Nat.xor_comm, Nat.xor_left_comm] using hx

-- A larger option set gives the same product if it still excludes each original operand.
theorem generalized_mul {a b : ℕ} {P Q : ℕ → Prop} (ha : IsMex a P) (hb : IsMex b Q) :
    IsMex (nimMul a b) (fun z => ∃ p, P p ∧ ∃ q, Q q ∧ z = rect a b p q) := by
  constructor
  · intro z hz
    obtain ⟨p,hp,q,hq,he⟩ := (mul_spec a b).1 z hz
    exact ⟨p, ha.1 p hp, q, hb.1 q hq, he⟩
  · rintro ⟨p,hp,q,hq,he⟩
    exact rect_ne (show p ≠ a from fun e => ha.2 (e ▸ hp))
      (show q ≠ b from fun e => hb.2 (e ▸ hq)) he

theorem generalized_xor {a b : ℕ} {P Q : ℕ → Prop} (ha : IsMex a P) (hb : IsMex b Q) :
    IsMex (a ^^^ b) (fun z => (∃ p, P p ∧ z = p ^^^ b) ∨ (∃ q, Q q ∧ z = a ^^^ q)) := by
  constructor
  · intro z hz
    rcases Nat.lt_xor_cases hz with h | h
    · exact Or.inl ⟨z ^^^ b, ha.1 _ h, by simp⟩
    · exact Or.inr ⟨z ^^^ a, hb.1 _ h, by simp [Nat.xor_comm z]⟩
  · rintro (⟨p,hp,he⟩ | ⟨q,hq,he⟩)
    · exact ha.2 ((Nat.xor_left_inj.mp he) ▸ hp)
    · exact hb.2 ((Nat.xor_right_inj.mp he) ▸ hq)

theorem nm_zero (a : ℕ) : nimMul a 0 = 0 := by
  refine (mul_spec _ _).unique ⟨by simp, by simp⟩

theorem nm_comm (a b : ℕ) : nimMul a b = nimMul b a := by
  generalize hn : a + b = n
  induction n using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    apply (mul_spec a b).unique
    convert mul_spec b a using 1
    funext z
    apply propext
    have flip (p q : ℕ) (hp : p < a) (hq : q < b) :
        rect a b p q = rect b a q p := by
      unfold rect
      rw [ih (p+b) (by omega) p b rfl, ih (a+q) (by omega) a q rfl,
        ih (p+q) (by omega) p q rfl]
      rw [Nat.xor_comm (nimMul b p) (nimMul q a)]
    constructor
    · rintro ⟨p,hp,q,hq,he⟩
      exact ⟨q,hq,p,hp,he.trans (flip p q hp hq)⟩
    · rintro ⟨q,hq,p,hp,he⟩
      exact ⟨p,hp,q,hq,he.trans (flip p q hp hq).symm⟩

theorem nm_one (a : ℕ) : nimMul a 1 = a := by
  induction a using Nat.strong_induction_on with
  | h a ih =>
    apply (mul_spec a 1).unique
    constructor
    · intro z hz
      exact ⟨z,hz,0,by omega,by simp [rect, nm_zero, ih z hz]⟩
    · rintro ⟨p,hp,q,hq,he⟩
      obtain rfl : q = 0 := by omega
      simp [rect, nm_zero, ih p hp] at he
      omega

theorem IsMex.congr {n : ℕ} {P Q : ℕ → Prop} (h : IsMex n P) (e : ∀ z, P z ↔ Q z) :
    IsMex n Q :=
  ⟨fun z hz => (e z).mp (h.1 z hz), fun hn => h.2 ((e n).mpr hn)⟩

theorem nm_distrib (a b c : ℕ) : nimMul (a ^^^ b) c = nimMul a c ^^^ nimMul b c := by
  generalize hn : a + b + c = n
  induction n using Nat.strong_induction_on generalizing a b c with
  | h n ih =>
    have hA : IsMex a (· < a) := ⟨fun _ h => h, lt_irrefl _⟩
    have hB : IsMex b (· < b) := ⟨fun _ h => h, lt_irrefl _⟩
    have hC : IsMex c (· < c) := ⟨fun _ h => h, lt_irrefl _⟩
    have hl := generalized_mul (generalized_xor hA hB) hC
    have hr := generalized_xor (mul_spec a c) (mul_spec b c)
    apply hl.unique
    apply hr.congr
    intro z
    have pleft (p q : ℕ) (hp : p < a) (hq : q < c) :
        rect (a ^^^ b) c (p ^^^ b) q = rect a c p q ^^^ nimMul b c := by
      unfold rect
      rw [ih (p+b+c) (by omega) p b c rfl, ih (a+b+q) (by omega) a b q rfl,
        ih (p+b+q) (by omega) p b q rfl]
      simp only [Nat.xor_assoc, Nat.xor_comm, Nat.xor_left_comm, Nat.xor_xor_cancel_left]
    have pright (p q : ℕ) (hp : p < b) (hq : q < c) :
        rect (a ^^^ b) c (a ^^^ p) q = nimMul a c ^^^ rect b c p q := by
      unfold rect
      rw [ih (a+p+c) (by omega) a p c rfl, ih (a+b+q) (by omega) a b q rfl,
        ih (a+p+q) (by omega) a p q rfl]
      simp only [Nat.xor_assoc, Nat.xor_comm, Nat.xor_left_comm, Nat.xor_xor_cancel_left]
    constructor
    · rintro (⟨_,⟨p,hp,q,hq,rfl⟩,rfl⟩ | ⟨_,⟨p,hp,q,hq,rfl⟩,rfl⟩)
      · exact ⟨p ^^^ b, Or.inl ⟨p,hp,rfl⟩, q,hq,(pleft p q hp hq).symm⟩
      · exact ⟨a ^^^ p, Or.inr ⟨p,hp,rfl⟩, q,hq,(pright p q hp hq).symm⟩
    · rintro ⟨_,(⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩),q,hq,rfl⟩
      · exact Or.inl ⟨_,⟨p,hp,q,hq,rfl⟩,pleft p q hp hq⟩
      · exact Or.inr ⟨_,⟨p,hp,q,hq,rfl⟩,pright p q hp hq⟩

theorem nm_distrib' (a b c : ℕ) : nimMul a (b ^^^ c) = nimMul a b ^^^ nimMul a c := by
  rw [nm_comm a, nm_distrib, nm_comm b a, nm_comm c a]

theorem nm_assoc (a b c : ℕ) : nimMul (nimMul a b) c = nimMul a (nimMul b c) := by
  generalize hn : a + b + c = n
  induction n using Nat.strong_induction_on generalizing a b c with
  | h n ih =>
    have hA : IsMex a (· < a) := ⟨fun _ h => h, lt_irrefl _⟩
    have hC : IsMex c (· < c) := ⟨fun _ h => h, lt_irrefl _⟩
    have hl := generalized_mul (mul_spec a b) hC
    have hr := generalized_mul hA (mul_spec b c)
    apply hl.unique
    apply hr.congr
    intro z
    have same (p q r : ℕ) (hp : p < a) (hq : q < b) (hr : r < c) :
        rect (nimMul a b) c (rect a b p q) r =
          rect a (nimMul b c) p (rect b c q r) := by
      unfold rect
      simp only [nm_distrib, nm_distrib']
      rw [ih (p+b+c) (by omega) p b c rfl, ih (a+q+c) (by omega) a q c rfl,
        ih (p+q+c) (by omega) p q c rfl, ih (a+b+r) (by omega) a b r rfl,
        ih (p+b+r) (by omega) p b r rfl, ih (a+q+r) (by omega) a q r rfl,
        ih (p+q+r) (by omega) p q r rfl]
      ac_rfl
    constructor
    · rintro ⟨p,hp,_,⟨q,hq,r,hr,rfl⟩,rfl⟩
      exact ⟨_,⟨p,hp,q,hq,rfl⟩,r,hr,(same p q r hp hq hr).symm⟩
    · rintro ⟨_,⟨p,hp,q,hq,rfl⟩,r,hr,rfl⟩
      exact ⟨p,hp,_,⟨q,hq,r,hr,rfl⟩,same p q r hp hq hr⟩

def Nimber := ℕ

def label (a : Nimber) : ℕ := a
def nim (a : ℕ) : Nimber := a

theorem label_injective : Function.Injective label := fun _ _ h => h

instance : Zero Nimber := ⟨nim 0⟩
instance : One Nimber := ⟨nim 1⟩
instance : Add Nimber := ⟨fun a b => nim (label a ^^^ label b)⟩
instance : Neg Nimber := ⟨id⟩
noncomputable instance : Mul Nimber := ⟨fun a b => nim (nimMul (label a) (label b))⟩

noncomputable instance : CommRing Nimber := CommRing.ofMinimalAxioms
  (fun a b c => Nat.xor_assoc a b c) (fun a => Nat.zero_xor a) (fun a => Nat.xor_self a)
  nm_assoc nm_comm (fun a => (nm_comm 1 a).trans (nm_one a)) nm_distrib'

@[simp] theorem label_zero : label 0 = 0 := rfl
@[simp] theorem label_one : label 1 = 1 := rfl
@[simp] theorem label_nim (a : ℕ) : label (nim a) = a := rfl
@[simp] theorem label_add (a b : Nimber) : label (a + b) = label a ^^^ label b := rfl
@[simp] theorem label_mul (a b : Nimber) : label (a * b) = nimMul (label a) (label b) := rfl
theorem add_self_zero (a : Nimber) : a + a = 0 := Nat.xor_self a
theorem add_sq (a b : Nimber) : (a + b)^2 = a^2 + b^2 := by
  calc
    (a+b)^2 = a^2 + b^2 + a*b + a*b := by ring
    _ = a^2 + b^2 := by rw [add_assoc, add_self_zero, add_zero]

theorem mul_ne {a b : Nimber} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  have h := @rect_ne (label a) (label b) 0 0 (Ne.symm ha) (Ne.symm hb)
  intro e
  apply h
  simpa [rect, nm_zero, nm_comm 0] using congrArg label e

instance : NoZeroDivisors Nimber := ⟨fun {a b} h => by
  by_contra! hn
  exact mul_ne hn.1 hn.2 h⟩

instance : Nontrivial Nimber := ⟨⟨0, 1, fun e => Nat.zero_ne_one (congrArg label e)⟩⟩

end OMA.Nim356098


namespace OMA.Nim356098
open OMA.S_mo_356098

/- The tower of segments with two digits over the preceding segment -/

def q (k : ℕ) : ℕ := 2 ^ 2 ^ k
def a (k : ℕ) : Nimber := nim (q k)
def c (k : ℕ) : Nimber := nim (q k / 2)
def g (k : ℕ) : Nimber := nim (q k - 1)
def Below (k : ℕ) (x : Nimber) : Prop := label x < q k
noncomputable def AS (x : Nimber) : Nimber := x^2 + x

theorem q_two (k : ℕ) : 2 ≤ q k := by
  unfold q
  exact Nat.le_self_pow (by positivity) _
theorem q_pos (k : ℕ) : 0 < q k := by have := q_two k; omega
theorem q_succ (k : ℕ) : q (k+1) = q k * q k := by
  simp only [q, pow_succ (2 : ℕ) k, Nat.mul_two, pow_add]
theorem q_even (k : ℕ) : 2 ∣ q k := by
  unfold q
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero k (by decide : (2 : ℕ) ≠ 0))
  rw [hi, pow_succ]
  exact dvd_mul_left _ _
theorem q_half (k : ℕ) : q (k+1) / 2 = q k * (q k / 2) := by
  rw [q_succ, Nat.mul_div_assoc _ (q_even k)]

theorem below_zero (k : ℕ) : Below k 0 := q_pos k
theorem below_one (k : ℕ) : Below k 1 := q_two k
theorem below_c (k : ℕ) : Below k (c k) := Nat.div_lt_self (q_pos k) (by decide)
theorem below_g (k : ℕ) : Below k (g k) := Nat.sub_lt (q_pos k) (by decide)
theorem below_add {k : ℕ} {x y : Nimber} (hx : Below k x) (hy : Below k y) :
    Below k (x+y) := Nat.xor_lt_two_pow hx hy
theorem below_succ {k : ℕ} {x : Nimber} (hx : Below k x) : Below (k+1) x := by
  unfold Below at *
  rw [q_succ]
  have h := q_two k
  nlinarith

theorem below_from_three (j : ℕ) {x : Nimber} (hx : Below 3 x) : Below (3+j) x := by
  induction j with
  | zero => exact hx
  | succ j h => exact below_succ h

theorem label_nim_inj {x y : ℕ} (h : nim x = nim y) : x = y := congrArg label h
theorem AS_add_one (x : Nimber) : AS (x+1) = AS x := by
  unfold AS
  rw [add_sq, one_pow]
  calc
    x^2 + 1 + (x+1) = x^2 + x + (1+1) := by abel
    _ = x^2 + x := by rw [add_self_zero, add_zero]

-- The image of AS has least missing value c, and adding c reaches the other coset.
structure Segment (k : ℕ) : Prop where
  closed : ∀ {x y : Nimber}, Below k x → Below k y → Below k (x*y)
  cover : ∀ {x : Nimber}, label x < q k / 2 → ∃ u, Below k u ∧ AS u = x
  missing : ¬ ∃ u, Below k u ∧ AS u = c k
  cosets : ∀ {x : Nimber}, Below k x → ∃ u, Below k u ∧ (AS u = x ∨ AS u = x + c k)

instance : IsDomain Nimber := NoZeroDivisors.to_isDomain _

theorem surject_segment {k : ℕ} {f : Nimber → Nimber} (h : Function.Injective f)
    (hf : ∀ x, Below k x → Below k (f x)) {y : Nimber} (hy : Below k y) :
    ∃ x, Below k x ∧ f x = y := by
  let F : Fin (q k) → Fin (q k) := fun i =>
    ⟨label (f (nim i.val)), hf _ i.isLt⟩
  have hi : Function.Injective F := by
    intro i j e
    apply Fin.ext
    exact label_nim_inj (h (label_injective (congrArg Fin.val e)))
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective hi ⟨label y, hy⟩
  exact ⟨nim i.val, i.isLt, label_injective (congrArg Fin.val hi)⟩

theorem square_surject {k : ℕ} (S : Segment k) {x : Nimber} (hx : Below k x) :
    ∃ y, Below k y ∧ y^2 = x := by
  apply surject_segment (f := fun y => y^2) _ (fun y hy => by simpa only [pow_two] using S.closed hy hy) hx
  intro u v huv
  change u^2 = v^2 at huv
  have hz : (u+v)^2 = 0 := by rw [add_sq, huv, add_self_zero]
  have h : u + v = 0 := (pow_eq_zero_iff (by decide : 2 ≠ 0)).mp hz
  have := congrArg (· + v) h
  simpa only [add_assoc, add_self_zero, add_zero, zero_add] using this

theorem xor_digit (w x y r s : ℕ) (hr : r < 2 ^ w) (hs : s < 2 ^ w) :
    (2 ^ w * x + r) ^^^ (2 ^ w * y + s) = 2 ^ w * (x ^^^ y) + (r ^^^ s) := by
  have hrs : r ^^^ s < 2 ^ w := Nat.xor_lt_two_pow hr hs
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ hr, Nat.testBit_two_pow_mul_add _ hs,
    Nat.testBit_two_pow_mul_add _ hrs]
  by_cases hi : i < w
  · simp [hi, Nat.testBit_xor]
  · simp [hi, Nat.testBit_xor]

theorem xor_join {k : ℕ} {u : ℕ} (hu : u < q k) (v : ℕ) :
    u ^^^ (q k * v) = q k * v + u := by
  simpa [q] using xor_digit (2^k) 0 v u 0 hu (q_pos k)

theorem a_mul_label {k : ℕ} (S : Segment k) {b : ℕ} (hb : b < q k) :
    nimMul (q k) b = q k * b := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    apply (mul_spec _ _).unique
    have option {p r : ℕ} (hp : p < q k) (hr : r < b) :
        rect (q k) b p r = q k * r + nimMul p (b ^^^ r) := by
      have hl : nimMul p (b ^^^ r) < q k :=
        S.closed (x := nim p) (y := nim (b ^^^ r)) hp (Nat.xor_lt_two_pow hb (hr.trans hb))
      unfold rect
      rw [ih r hr (hr.trans hb)]
      rw [Nat.xor_right_comm, ← nm_distrib', xor_join hl]
    constructor
    · intro z hz
      have hr : z / q k < b := (Nat.div_lt_iff_lt_mul (q_pos k)).mpr (by simpa [mul_comm] using hz)
      let d : Nimber := nim (b ^^^ (z / q k))
      have hd : Below k d := Nat.xor_lt_two_pow hb (hr.trans hb)
      have hdn : d ≠ 0 := Nat.xor_ne_zero_iff.mpr (Ne.symm hr.ne)
      obtain ⟨p, hp, he⟩ := surject_segment (f := fun p => d*p) (mul_right_injective₀ hdn)
        (fun _ h => S.closed hd h) (y := nim (z % q k)) (Nat.mod_lt _ (q_pos k))
      refine ⟨label p, hp, z / q k, hr, ?_⟩
      rw [option hp hr, nm_comm]
      change z = q k * (z / q k) + label (d * p)
      rw [he]
      exact (Nat.div_add_mod z (q k)).symm
    · rintro ⟨p,hp,r,hr,he⟩
      rw [option hp hr] at he
      have hl : nimMul p (b ^^^ r) < q k :=
        S.closed (x := nim p) (y := nim (b ^^^ r)) hp (Nat.xor_lt_two_pow hb (hr.trans hb))
      have hstep := Nat.mul_le_mul_left (q k) (Nat.succ_le_of_lt hr)
      rw [Nat.mul_succ] at hstep
      omega

theorem label_join {k : ℕ} (S : Segment k) {u v : Nimber} (hu : Below k u) (hv : Below k v) :
    label (u + a k * v) = q k * label v + label u := by
  simp only [label_add, label_mul, a, label_nim, a_mul_label S hv, xor_join hu]

theorem pack_lt {q i j : ℕ} (hi : i < q) (hj : j < q) : q*i+j < q*q := by
  have h := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hi)
  rw [Nat.mul_succ] at h
  omega

theorem below_join {k : ℕ} (S : Segment k) {u v : Nimber} (hu : Below k u) (hv : Below k v) :
    Below (k+1) (u + a k * v) := by
  unfold Below
  rw [q_succ, label_join S hu hv]
  exact pack_lt hv hu

theorem join_inj {k : ℕ} (S : Segment k) {u v u' v' : Nimber}
    (hu : Below k u) (hv : Below k v) (hu' : Below k u') (hv' : Below k v')
    (he : u + a k * v = u' + a k * v') : u = u' ∧ v = v' := by
  have h := congrArg label he
  rw [label_join S hu hv, label_join S hu' hv'] at h
  have hh := congrArg (· / q k) h
  simp only [Nat.mul_add_div (q_pos k), Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hu', add_zero] at hh
  obtain rfl : v = v' := label_injective hh
  exact ⟨label_injective (by omega), rfl⟩

theorem split_digits {k : ℕ} (S : Segment k) {x : Nimber} (hx : Below (k+1) x) :
    ∃ u v, Below k u ∧ Below k v ∧ x = u + a k * v := by
  unfold Below at hx
  rw [q_succ] at hx
  have hu : Below k (nim (label x % q k)) := Nat.mod_lt _ (q_pos k)
  have hv : Below k (nim (label x / q k)) := (Nat.div_lt_iff_lt_mul (q_pos k)).mpr hx
  refine ⟨_, _, hu, hv, label_injective ?_⟩
  rw [label_join S hu hv]
  exact (Nat.div_add_mod (label x) (q k)).symm

theorem a_sq {k : ℕ} (S : Segment k) : (a k)^2 = c k + a k := by
  have form {p r : ℕ} (hp : p < q k) (hr : r < q k) :
      rect (q k) (q k) p r = q k * (p ^^^ r) + nimMul p r := by
    have hpr : nimMul p r < q k := S.closed (x := nim p) (y := nim r) hp hr
    rw [rect, nm_comm p, ← nm_distrib', a_mul_label S (Nat.xor_lt_two_pow hp hr),
      Nat.xor_comm, xor_join hpr]
  have norm_p (p : Nimber) : p * (p + 1) = AS p := by rw [AS, mul_add, mul_one, pow_two]
  have hc := below_c k
  apply label_injective
  rw [pow_two, label_mul, a, label_nim]
  have rhs : label (c k + nim (q k)) = q k + q k / 2 := by
    simpa only [label_add, c, label_nim, mul_one] using xor_join hc 1
  rw [rhs]
  apply (mul_spec _ _).unique
  constructor
  · intro z hz
    by_cases h : z < q k
    · obtain ⟨u, hu, he⟩ := square_surject S (x := nim z) h
      refine ⟨label u, hu, label u, hu, ?_⟩
      rw [form hu hu, Nat.xor_self, mul_zero, zero_add]
      exact (congrArg label (by simpa only [pow_two] using he : u*u = nim z)).symm
    · have hs : label (nim (z - q k)) < q k / 2 := by change z-q k < q k / 2; omega
      obtain ⟨u, hu, he⟩ := S.cover hs
      have hu' := below_add hu (below_one k)
      refine ⟨label u, hu, label (u+1), hu', ?_⟩
      rw [form hu hu']
      have e : nimMul (label u) (label u ^^^ 1) = z - q k :=
        congrArg label ((norm_p u).trans he)
      simp only [label_add, label_one, Nat.xor_xor_cancel_left, mul_one, e]
      omega
  · rintro ⟨p,hp,r,hr,he⟩
    rw [form hp hr] at he
    have hpr : nimMul p r < q k := S.closed (x := nim p) (y := nim r) hp hr
    have hc' : q k / 2 < q k := hc
    have eq := congrArg (· / q k) he
    rw [show q k + q k / 2 = q k * 1 + q k / 2 by rw [mul_one],
      Nat.mul_add_div (q_pos k), Nat.mul_add_div (q_pos k), Nat.div_eq_of_lt hc',
      Nat.div_eq_of_lt hpr, add_zero, add_zero] at eq
    have hr' : r = p ^^^ 1 := by
      rw [eq, Nat.xor_xor_cancel_left]
    apply S.missing
    refine ⟨nim p, hp, label_injective ?_⟩
    rw [← norm_p]
    have he' : nimMul p r = q k / 2 := by rw [← eq, mul_one] at he; omega
    simpa only [label_mul, label_add, label_nim, label_one, c, ← hr'] using he'


theorem c_succ {k : ℕ} (S : Segment k) : c (k+1) = a k * c k := by
  apply label_injective
  simpa only [label_mul, a, c, label_nim, q_half] using
    (a_mul_label S (b := q k / 2) (below_c k)).symm

theorem g_succ {k : ℕ} (S : Segment k) : g (k+1) = g k * (a k + 1) := by
  rw [mul_add, mul_one, mul_comm (g k) (a k), add_comm (a k * g k) (g k)]
  apply label_injective
  rw [label_join S (below_g k) (below_g k)]
  change q (k+1) - 1 = q k * (q k - 1) + (q k - 1)
  rw [q_succ, Nat.mul_sub_left_distrib, mul_one]
  have h := q_pos k
  have h' : q k ≤ q k * q k := Nat.le_mul_self _
  omega

theorem mul_digits_aux (A C u v s t : Nimber) (h : A^2 = C + A) :
    (u + A*v)*(s + A*t) = (u*s + C*(v*t)) + A*(u*t + v*s + v*t) := by
  calc
    _ = u*s + A*(u*t + v*s) + A^2*(v*t) := by ring
    _ = _ := by rw [h]; ring

theorem mul_digits {k : ℕ} (S : Segment k) (u v s t : Nimber) :
    (u + a k*v)*(s + a k*t) = (u*s + c k*(v*t)) + a k*(u*t + v*s + v*t) :=
  mul_digits_aux _ _ _ _ _ _ (a_sq S)

theorem AS_digits {k : ℕ} (S : Segment k) (u v : Nimber) :
    AS (u + a k*v) = (AS u + c k*v^2) + a k*AS v := by
  unfold AS
  rw [add_sq, mul_pow, a_sq S]
  ring

theorem AS_lift {k : ℕ} (S : Segment k) {u v w : Nimber}
    (hu : Below k u) (hw : Below k w) (he : AS w = v) :
    ∃ x, Below (k+1) x ∧ AS x = u + a k*v := by
  have hw2 : Below k (w^2) := by simpa only [pow_two] using S.closed hw hw
  let d := c k*w^2
  have hd : Below k d := S.closed (below_c k) hw2
  obtain ⟨p, hp, h | h⟩ := S.cosets (below_add hu hd)
  · refine ⟨p + a k*w, below_join S hp hw, ?_⟩
    rw [AS_digits S, he, h]
    change (u+d+d) + a k*v = _
    rw [add_assoc u, add_self_zero, add_zero]
  · have hw' := below_add hw (below_one k)
    refine ⟨p + a k*(w+1), below_join S hp hw', ?_⟩
    rw [AS_digits S, AS_add_one, he, add_sq, one_pow, mul_add, mul_one, h]
    change (u+d+c k+(d+c k)) + a k*v = _
    rw [add_assoc u, add_assoc u, add_self_zero, add_zero]

theorem segment_succ {k : ℕ} (S : Segment k) : Segment (k+1) := by
  constructor
  · intro x y hx hy
    obtain ⟨u,v,hu,hv,rfl⟩ := split_digits S hx
    obtain ⟨s,t,hs,ht,rfl⟩ := split_digits S hy
    rw [mul_digits S]
    exact below_join S (below_add (S.closed hu hs) (S.closed (below_c k) (S.closed hv ht)))
      (below_add (below_add (S.closed hu ht) (S.closed hv hs)) (S.closed hv ht))
  · intro x hx
    have hbase : Below (k+1) x := hx.trans (Nat.div_lt_self (q_pos _) (by decide))
    obtain ⟨u,v,hu,hv,rfl⟩ := split_digits S hbase
    rw [label_join S hu hv, q_half] at hx
    have hv' : label v < q k / 2 := by
      by_contra! h
      exact (not_le_of_gt hx) ((Nat.mul_le_mul_left _ h).trans (Nat.le_add_right _ _))
    obtain ⟨w,hw,he⟩ := S.cover hv'
    exact AS_lift S hu hw he
  · rintro ⟨x,hx,he⟩
    obtain ⟨u,v,hu,hv,rfl⟩ := split_digits S hx
    rw [AS_digits S, c_succ S, ← zero_add (a k*c k)] at he
    have hsu : Below k (u^2) := by simpa only [pow_two] using S.closed hu hu
    have hsv : Below k (v^2) := by simpa only [pow_two] using S.closed hv hv
    have hASu : Below k (AS u) := below_add hsu hu
    have hASv : Below k (AS v) := below_add hsv hv
    have hleft := below_add hASu (S.closed (below_c k) hsv)
    exact S.missing ⟨v, hv, (join_inj S hleft hASv (below_zero k) (below_c k) he).2⟩
  · intro x hx
    obtain ⟨u,v,hu,hv,rfl⟩ := split_digits S hx
    obtain ⟨w,hw,h | h⟩ := S.cosets hv
    · obtain ⟨z,hz,he⟩ := AS_lift S hu hw h
      exact ⟨z,hz,Or.inl he⟩
    · obtain ⟨z,hz,he⟩ := AS_lift S hu hw h
      refine ⟨z,hz,Or.inr ?_⟩
      rwa [c_succ S, add_assoc, ← mul_add]

theorem below_base {x : Nimber} (hx : Below 0 x) : x = 0 ∨ x = 1 := by
  change label x < 2 at hx
  have h : label x = 0 ∨ label x = 1 := by omega
  rcases h with h | h
  · exact Or.inl (label_injective h)
  · exact Or.inr (label_injective h)

theorem AS_zero : AS 0 = 0 := by simp [AS]
theorem AS_one : AS 1 = 0 := by simp [AS, add_self_zero]

theorem segment_base : Segment 0 := by
  constructor
  · intro x y hx hy
    rcases below_base hx with rfl | rfl
    · simpa only [zero_mul] using below_zero 0
    · simpa only [one_mul] using hy
  · intro x hx
    change label x < 1 at hx
    obtain rfl : x = 0 := label_injective (by simpa only [label_zero] using Nat.lt_one_iff.mp hx)
    exact ⟨0, below_zero _, AS_zero⟩
  · rintro ⟨x,hx,he⟩
    have hzero : AS x = 0 := by rcases below_base hx with rfl | rfl <;> first | exact AS_zero | exact AS_one
    rw [hzero] at he
    exact Nat.zero_ne_one (congrArg label he)
  · intro x hx
    refine ⟨0, below_zero _, ?_⟩
    rcases below_base hx with rfl | rfl
    · exact Or.inl AS_zero
    · exact Or.inr (AS_zero.trans (add_self_zero 1).symm)

theorem segment (k : ℕ) : Segment k := by
  induction k with
  | zero => exact segment_base
  | succ k h => exact segment_succ h

end OMA.Nim356098

namespace OMA.Nim356098

/- Quadratic norms and their action on the generator candidate -/

def low (k : ℕ) (x : Nimber) : Nimber := nim (label x % q k)
def high (k : ℕ) (x : Nimber) : Nimber := nim (label x / q k)

theorem low_join {k : ℕ} (S : Segment k) {u v : Nimber} (hu : Below k u) (hv : Below k v) :
    low k (u + a k*v) = u := by
  apply label_injective
  change label (u + a k*v) % q k = label u
  rw [label_join S hu hv, Nat.mul_add_mod, Nat.mod_eq_of_lt hu]

theorem high_join {k : ℕ} (S : Segment k) {u v : Nimber} (hu : Below k u) (hv : Below k v) :
    high k (u + a k*v) = v := by
  apply label_injective
  change label (u + a k*v) / q k = label v
  rw [label_join S hu hv, Nat.mul_add_div (q_pos k), Nat.div_eq_of_lt hu, add_zero]

noncomputable def conj (k : ℕ) (x : Nimber) : Nimber := x + high k x
noncomputable def norm (k : ℕ) (x : Nimber) : Nimber :=
  (low k x)^2 + low k x*high k x + c k*(high k x)^2

theorem norm_join {k : ℕ} (S : Segment k) {u v : Nimber}
    (hu : Below k u) (hv : Below k v) :
    norm k (u + a k*v) = u^2 + u*v + c k*v^2 := by
  rw [norm, low_join S hu hv, high_join S hu hv]

theorem norm_below {k : ℕ} {x : Nimber} (hx : Below (k+1) x) : Below k (norm k x) := by
  have S := segment k
  obtain ⟨u,v,hu,hv,rfl⟩ := split_digits S hx
  rw [norm_join S hu hv, pow_two, pow_two]
  exact below_add (below_add (S.closed hu hu) (S.closed hu hv))
    (S.closed (below_c k) (S.closed hv hv))

theorem conj_join {k : ℕ} (S : Segment k) {u v : Nimber} (hu : Below k u) (hv : Below k v) :
    conj k (u + a k*v) = u + (a k+1)*v := by
  rw [conj, high_join S hu hv]
  ring

theorem a_add_one_sq {k : ℕ} (S : Segment k) : (a k+1)^2 = c k + (a k+1) := by
  rw [add_sq, a_sq S, one_pow, add_assoc]

theorem conj_mul (k : ℕ) {x y : Nimber} (hx : Below (k+1) x) (hy : Below (k+1) y) :
    conj k (x*y) = conj k x*conj k y := by
  have S := segment k
  obtain ⟨u,v,hu,hv,rfl⟩ := split_digits S hx
  obtain ⟨s,t,hs,ht,rfl⟩ := split_digits S hy
  rw [mul_digits S, conj_join S hu hv, conj_join S hs ht,
    conj_join S (below_add (S.closed hu hs) (S.closed (below_c k) (S.closed hv ht)))
      (below_add (below_add (S.closed hu ht) (S.closed hv hs)) (S.closed hv ht))]
  exact (mul_digits_aux _ _ _ _ _ _ (a_add_one_sq S)).symm

theorem mul_conj (k : ℕ) {x : Nimber} (hx : Below (k+1) x) :
    x * conj k x = norm k x := by
  have S := segment k
  obtain ⟨u,v,hu,hv,rfl⟩ := split_digits S hx
  have he : conj k (u + a k*v) = (u+v) + a k*v := by
    rw [conj_join S hu hv]
    ring
  have hz : u*v + v*(u+v) + v*v = 0 := by
    calc
      _ = (u*v+u*v)+(v*v+v*v) := by ring
      _ = _ := by rw [add_self_zero, add_self_zero, add_zero]
  rw [he, mul_digits S, hz, mul_zero, add_zero, norm_join S hu hv]
  ring

theorem norm_mul (k : ℕ) {x y : Nimber} (hx : Below (k+1) x) (hy : Below (k+1) y) :
    norm k (x*y) = norm k x*norm k y := by
  rw [← mul_conj k ((segment (k+1)).closed hx hy), conj_mul k hx hy,
    ← mul_conj k hx, ← mul_conj k hy]
  ac_rfl

theorem norm_of_base {k : ℕ} {x : Nimber} (hx : Below k x) : norm k x = x^2 := by
  have he := norm_join (segment k) hx (below_zero k)
  simpa only [mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0)] using he

theorem norm_one (k : ℕ) : norm k 1 = 1 := by rw [norm_of_base (below_one k), one_pow]

theorem below_pow {k : ℕ} {x : Nimber} (hx : Below k x) (j : ℕ) : Below k (x^j) := by
  induction j with
  | zero => simpa only [pow_zero] using below_one k
  | succ j h => rw [pow_succ]; exact (segment k).closed h hx

theorem norm_pow (k : ℕ) {x : Nimber} (hx : Below (k+1) x) (j : ℕ) :
    norm k (x^j) = (norm k x)^j := by
  induction j with
  | zero => simp only [pow_zero, norm_one]
  | succ j h => rw [pow_succ, norm_mul k (below_pow hx j) hx, h, pow_succ]

theorem a_below_succ (k : ℕ) : Below (k+1) (a k) := by
  simpa only [mul_one, zero_add] using
    below_join (segment k) (below_zero k) (below_one k)

theorem norm_a (k : ℕ) : norm k (a k) = c k := by
  simpa only [mul_one, zero_add, zero_pow (by decide : 2 ≠ 0), zero_mul, one_pow] using
    norm_join (segment k) (below_zero k) (below_one k)

theorem norm_a_add_one (k : ℕ) : norm k (a k+1) = c k := by
  rw [add_comm (a k)]
  have h := norm_join (segment k) (below_one k) (below_one k)
  simpa only [mul_one, one_pow, add_self_zero, zero_add] using h

theorem norm_g_succ (k : ℕ) : norm k (g (k+1)) = (g k)^2*c k := by
  rw [g_succ (segment k), norm_mul k (below_succ (below_g k))
    (below_add (a_below_succ k) (below_one (k+1))), norm_of_base (below_g k), norm_a_add_one]

theorem norm_c_succ (k : ℕ) : norm k (c (k+1)) = (c k)^3 := by
  rw [c_succ (segment k), norm_mul k (a_below_succ k) (below_succ (below_c k)),
    norm_a, norm_of_base (below_c k)]
  ring

theorem norm_powers (k m n : ℕ) :
    norm k ((g (k+1))^m*(c (k+1))^n) = (g k)^(2*m)*(c k)^(m+3*n) := by
  rw [norm_mul k (below_pow (below_g _) m) (below_pow (below_c _) n),
    norm_pow k (below_g _) m, norm_pow k (below_c _) n, norm_g_succ, norm_c_succ,
    mul_pow, ← pow_mul, ← pow_mul, mul_assoc, ← pow_add]

noncomputable def down : ℕ → Nimber → Nimber
  | 0, x => x
  | j+1, x => down j (norm (3+j) x)

def descendExponents : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, m, n => (m,n)
  | j+1, m, n => descendExponents j (2*m) (m+3*n)

theorem down_powers (j m n : ℕ) :
    down j ((g (3+j))^m*(c (3+j))^n) =
      (g 3)^(descendExponents j m n).1 * (c 3)^(descendExponents j m n).2 := by
  induction j generalizing m n with
  | zero => rfl
  | succ j h =>
    rw [down, show 3+(j+1) = (3+j)+1 by omega, norm_powers, h, descendExponents]

theorem down_pow (j : ℕ) {x : Nimber} (hx : Below (3+j) x) (m : ℕ) :
    down j (x^m) = (down j x)^m := by
  induction j generalizing x with
  | zero => rfl
  | succ j h =>
    rw [down, down, norm_pow (3+j) hx, h (norm_below hx)]

theorem down_base (j : ℕ) {x : Nimber} (hx : Below 3 x) :
    down j x = x^(2^j) := by
  induction j generalizing x with
  | zero => simp [down]
  | succ j h =>
    rw [down, norm_of_base (below_from_three j hx), h (below_pow hx 2),
      ← pow_mul, pow_succ, Nat.mul_comm 2]

end OMA.Nim356098

namespace OMA.Nim356098
open OMA.S_mo_356098

/- Product checks in the 256-element field -/

def fastMul : ℕ → ℕ → ℕ → ℕ
  | 0, x, y => x*y
  | k+1, x, y =>
      let u := x % q k
      let v := x / q k
      let s := y % q k
      let t := y / q k
      let vt := fastMul k v t
      q k * (fastMul k u t ^^^ fastMul k v s ^^^ vt) +
        (fastMul k u s ^^^ fastMul k (q k / 2) vt)

theorem fastMul_spec (k : ℕ) {x y : Nimber} (hx : Below k x) (hy : Below k y) :
    label (x*y) = fastMul k (label x) (label y) := by
  induction k generalizing x y with
  | zero =>
    rcases below_base hx with rfl | rfl
    · simp [fastMul]
    · simp [fastMul]
  | succ k ih =>
    have S := segment k
    obtain ⟨u,v,hu,hv,rfl⟩ := split_digits S hx
    obtain ⟨s,t,hs,ht,rfl⟩ := split_digits S hy
    have hvt := S.closed hv ht
    have hL := below_add (S.closed hu hs) (S.closed (below_c k) hvt)
    have hH := below_add (below_add (S.closed hu ht) (S.closed hv hs)) hvt
    rw [fastMul, mul_digits S, label_join S hL hH]
    rw [label_join S hu hv, label_join S hs ht]
    simp only [label_add, ih hu ht, ih hv hs, ih hu hs, ih (below_c k) hvt, ih hv ht,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hs, Nat.mul_add_div (q_pos k),
      Nat.div_eq_of_lt hu, Nat.div_eq_of_lt hs, add_zero]
    rfl

theorem mul3 {x y z : ℕ} (hx : x < 256) (hy : y < 256) (he : fastMul 3 x y = z) :
    nim x * nim y = nim z :=
  label_injective ((fastMul_spec 3 hx hy).trans he)

theorem square_step {b : Nimber} {n t v : ℕ} (ht : t < 256)
    (h : b^n = nim t) (he : fastMul 3 t t = v) : b^(n*2) = nim v := by
  rw [pow_mul, pow_two, h]
  exact mul3 ht ht he

theorem square_mul_step {b n t v z : ℕ} (hb : b < 256) (ht : t < 256) (hv : v < 256)
    (h : (nim b)^n = nim t) (hs : fastMul 3 t t = v) (hm : fastMul 3 v b = z) :
    (nim b)^(n*2+1) = nim z := by
  rw [pow_succ, square_step ht h hs]
  exact mul3 hv hb hm

-- Each step checks a nim product on at most eight bits.
theorem pow_255_1024 : (nim 255)^1024 = nim 205 := by
  have h1 : (nim 255)^1 = nim 255 := pow_one _
  have h2 : (nim 255)^2 = nim 156 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 1) (t := 255) (v := 156) (by omega) h1 rfl)
  have h4 : (nim 255)^4 = nim 205 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 2) (t := 156) (v := 205) (by omega) h2 rfl)
  have h8 : (nim 255)^8 = nim 179 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 4) (t := 205) (v := 179) (by omega) h4 rfl)
  have h16 : (nim 255)^16 = nim 240 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 8) (t := 179) (v := 240) (by omega) h8 rfl)
  have h32 : (nim 255)^32 = nim 149 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 16) (t := 240) (v := 149) (by omega) h16 rfl)
  have h64 : (nim 255)^64 = nim 193 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 32) (t := 149) (v := 193) (by omega) h32 rfl)
  have h128 : (nim 255)^128 = nim 184 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 64) (t := 193) (v := 184) (by omega) h64 rfl)
  have h256 : (nim 255)^256 = nim 255 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 128) (t := 184) (v := 255) (by omega) h128 rfl)
  have h512 : (nim 255)^512 = nim 156 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 256) (t := 255) (v := 156) (by omega) h256 rfl)
  have h1024 : (nim 255)^1024 = nim 205 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 512) (t := 156) (v := 205) (by omega) h512 rfl)
  exact h1024

theorem pow_128_58025 : (nim 128)^58025 = nim 235 := by
  have h1 : (nim 128)^1 = nim 128 := pow_one _
  have h3 : (nim 128)^3 = nim 74 := by
    simpa only [Nat.reduceMul, Nat.reduceAdd] using
      (square_mul_step (b := 128) (n := 1) (t := 128) (v := 222) (z := 74)
        (by omega) (by omega) (by omega) h1 rfl rfl)
  have h7 : (nim 128)^7 = nim 47 := by
    simpa only [Nat.reduceMul, Nat.reduceAdd] using
      (square_mul_step (b := 128) (n := 3) (t := 74) (v := 105) (z := 47)
        (by omega) (by omega) (by omega) h3 rfl rfl)
  have h14 : (nim 128)^14 = nim 61 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 7) (t := 47) (v := 61) (by omega) h7 rfl)
  have h28 : (nim 128)^28 = nim 38 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 14) (t := 61) (v := 38) (by omega) h14 rfl)
  have h56 : (nim 128)^56 = nim 49 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 28) (t := 38) (v := 49) (by omega) h28 rfl)
  have h113 : (nim 128)^113 = nim 38 := by
    simpa only [Nat.reduceMul, Nat.reduceAdd] using
      (square_mul_step (b := 128) (n := 56) (t := 49) (v := 45) (z := 38)
        (by omega) (by omega) (by omega) h56 rfl rfl)
  have h226 : (nim 128)^226 = nim 49 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 113) (t := 38) (v := 49) (by omega) h113 rfl)
  have h453 : (nim 128)^453 = nim 38 := by
    simpa only [Nat.reduceMul, Nat.reduceAdd] using
      (square_mul_step (b := 128) (n := 226) (t := 49) (v := 45) (z := 38)
        (by omega) (by omega) (by omega) h226 rfl rfl)
  have h906 : (nim 128)^906 = nim 49 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 453) (t := 38) (v := 49) (by omega) h453 rfl)
  have h1813 : (nim 128)^1813 = nim 38 := by
    simpa only [Nat.reduceMul, Nat.reduceAdd] using
      (square_mul_step (b := 128) (n := 906) (t := 49) (v := 45) (z := 38)
        (by omega) (by omega) (by omega) h906 rfl rfl)
  have h3626 : (nim 128)^3626 = nim 49 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 1813) (t := 38) (v := 49) (by omega) h1813 rfl)
  have h7253 : (nim 128)^7253 = nim 38 := by
    simpa only [Nat.reduceMul, Nat.reduceAdd] using
      (square_mul_step (b := 128) (n := 3626) (t := 49) (v := 45) (z := 38)
        (by omega) (by omega) (by omega) h3626 rfl rfl)
  have h14506 : (nim 128)^14506 = nim 49 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 7253) (t := 38) (v := 49) (by omega) h7253 rfl)
  have h29012 : (nim 128)^29012 = nim 45 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 14506) (t := 49) (v := 45) (by omega) h14506 rfl)
  have h58025 : (nim 128)^58025 = nim 235 := by
    simpa only [Nat.reduceMul, Nat.reduceAdd] using
      (square_mul_step (b := 128) (n := 29012) (t := 45) (v := 62) (z := 235)
        (by omega) (by omega) (by omega) h29012 rfl rfl)
  exact h58025

theorem pow_7_15 : (nim 7)^15 = nim 1 := by
  have h1 : (nim 7)^1 = nim 7 := pow_one _
  have h3 : (nim 7)^3 = nim 10 := by
    simpa only [Nat.reduceMul, Nat.reduceAdd] using
      (square_mul_step (b := 7) (n := 1) (t := 7) (v := 4) (z := 10)
        (by omega) (by omega) (by omega) h1 rfl rfl)
  have h7 : (nim 7)^7 = nim 12 := by
    simpa only [Nat.reduceMul, Nat.reduceAdd] using
      (square_mul_step (b := 7) (n := 3) (t := 10) (v := 14) (z := 12)
        (by omega) (by omega) (by omega) h3 rfl rfl)
  have h15 : (nim 7)^15 = nim 1 := by
    simpa only [Nat.reduceMul, Nat.reduceAdd] using
      (square_mul_step (b := 7) (n := 7) (t := 12) (v := 11) (z := 1)
        (by omega) (by omega) (by omega) h7 rfl rfl)
  exact h15

theorem pow_16_15360 : (nim 16)^15360 = nim 138 := by
  have h1 : (nim 16)^1 = nim 16 := pow_one _
  have h3 : (nim 16)^3 = nim 152 := by
    simpa only [Nat.reduceMul, Nat.reduceAdd] using
      (square_mul_step (b := 16) (n := 1) (t := 16) (v := 24) (z := 152)
        (by omega) (by omega) (by omega) h1 rfl rfl)
  have h7 : (nim 16)^7 = nim 118 := by
    simpa only [Nat.reduceMul, Nat.reduceAdd] using
      (square_mul_step (b := 16) (n := 3) (t := 152) (v := 203) (z := 118)
        (by omega) (by omega) (by omega) h3 rfl rfl)
  have h15 : (nim 16)^15 = nim 171 := by
    simpa only [Nat.reduceMul, Nat.reduceAdd] using
      (square_mul_step (b := 16) (n := 7) (t := 118) (v := 78) (z := 171)
        (by omega) (by omega) (by omega) h7 rfl rfl)
  have h30 : (nim 16)^30 = nim 229 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 15) (t := 171) (v := 229) (by omega) h15 rfl)
  have h60 : (nim 16)^60 = nim 138 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 30) (t := 229) (v := 138) (by omega) h30 rfl)
  have h120 : (nim 16)^120 = nim 208 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 60) (t := 138) (v := 208) (by omega) h60 rfl)
  have h240 : (nim 16)^240 = nim 161 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 120) (t := 208) (v := 161) (by omega) h120 rfl)
  have h480 : (nim 16)^480 = nim 235 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 240) (t := 161) (v := 235) (by omega) h240 rfl)
  have h960 : (nim 16)^960 = nim 130 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 480) (t := 235) (v := 130) (by omega) h480 rfl)
  have h1920 : (nim 16)^1920 = nim 221 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 960) (t := 130) (v := 221) (by omega) h960 rfl)
  have h3840 : (nim 16)^3840 = nim 171 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 1920) (t := 221) (v := 171) (by omega) h1920 rfl)
  have h7680 : (nim 16)^7680 = nim 229 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 3840) (t := 171) (v := 229) (by omega) h3840 rfl)
  have h15360 : (nim 16)^15360 = nim 138 := by
    simpa only [Nat.reduceMul] using
      (square_step (n := 7680) (t := 229) (v := 138) (by omega) h7680 rfl)
  exact h15360

theorem nimPow_eq (x j : ℕ) : nim (nimPow x j) = (nim x)^j := by
  induction j with
  | zero => rfl
  | succ j h => rw [nimPow, pow_succ, ← h]; rfl

theorem gen_down : down 10 (g 13) = g 3 ^ 1024 * c 3 ^ 58025 := by
  have h := down_powers 10 1 0
  change down 10 (g 13 ^ 1 * c 13 ^ 0) = g 3 ^ 1024 * c 3 ^ 58025 at h
  simpa only [pow_one, pow_zero, mul_one] using h

theorem gen_image : (down 10 (g 13))^15 = 1 := by
  rw [gen_down]
  change ((nim 255)^1024 * (nim 128)^58025)^15 = 1
  rw [pow_255_1024, pow_128_58025, mul3 (by omega) (by omega) (rfl : fastMul 3 205 235 = 7)]
  exact pow_7_15

theorem witness_below : Below 3 (nim 16) := by
  change 16 < 256
  omega

theorem witness_image : (down 10 (nim 16))^15 ≠ 1 := by
  rw [down_base 10 witness_below, ← pow_mul]
  change (nim 16)^15360 ≠ 1
  rw [pow_16_15360]
  intro h
  have hn : (138 : ℕ) = 1 := congrArg label h
  omega

end OMA.Nim356098

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_356098.main) := by
  open OMA.Nim356098 in
  change ¬ ∀ k x : ℕ, 0 < x → x < q k →
    ∃ i : ℕ, OMA.S_mo_356098.nimPow (q k - 1) i = x
  intro h
  have hb : 16 < q 13 := below_from_three 10 witness_below
  obtain ⟨i, he⟩ := h 13 16 (by omega) hb
  have hi : (g 13)^i = nim 16 := by
    unfold g
    rw [← nimPow_eq, he]
  have hmap := congrArg (fun x => (down 10 x)^15) hi
  change (down 10 (g 13 ^ i))^15 = (down 10 (nim 16))^15 at hmap
  rw [down_pow 10 (below_g 13) i, pow_right_comm, gen_image, one_pow] at hmap
  exact witness_image hmap.symm

