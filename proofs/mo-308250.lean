import OMAStatements.S_mo_308250
import Mathlib

/-!
# Recovering a function from its two unlabelled axis lines

At an individual source the two lines can agree with another pair either
directly or crosswise. The latter case forces equal values off the diagonal.
A common reverse intercept is a row-wise pencil, and symmetry then forces
a multiple of multiplication. At an integer product the possible collision
between divisors b and d reduces to (b-1)(d-1)=1, hence b=d=2.
-/

namespace OMA.S_mo_308250

lemma swapX (x y z : ℝ) : Prod.swap ⁻¹' toX x y z = toY y x z := by
  ext ⟨a,b⟩
  simp [toX, toY, add_comm]

lemma swapY (x y z : ℝ) : Prod.swap ⁻¹' toY x y z = toX y x z := by
  ext ⟨a,b⟩
  simp [toX, toY, add_comm]

lemma reflected (x y z : ℝ) : mirror (pairLines x y z) = pairLines y x z := by
  simp [mirror, pairLines, Set.image_insert_eq, swapX, swapY, Set.pair_comm]

lemma cross (x z w : ℝ) (hx : x ≠ 0) (h : z*w=x*(z+w)) :
    toX x x z = toY x x w := by
  have hw : w-x ≠ 0 := by
    intro e
    rw [sub_eq_zero.mp e] at h
    nlinarith [sq_pos_of_ne_zero hx]
  ext ⟨a,b⟩
  simp only [toX, toY, Set.mem_ofPred_eq]
  have h1 : (w-x)*(z-x)=x^2 := by linarith
  constructor
  · intro e
    apply mul_left_cancel₀ hx
    linear_combination (w-x)*e - b*h1 + x*h
  · intro e
    apply mul_left_cancel₀ hw
    linear_combination x*e + b*h1 - x*h

lemma detect (x y z w : ℝ) (h : x ≠ 0 ∨ y ≠ 0) :
    pairLines x y z = pairLines x y w ↔ z = w ∨ (x = y ∧ z*w = x*(z+w)) := by
  unfold pairLines
  rw [Set.pair_eq_pair_iff]
  have px : (z,0) ∈ toX x y z := by simp [toX]
  have py : (0,z) ∈ toY x y z := by simp [toY]
  constructor
  · rintro (⟨a,b⟩|⟨a,b⟩) <;> rw [a] at px <;> rw [b] at py <;>
      simp only [toX, toY, Set.mem_ofPred_eq, mul_zero, zero_add, add_zero] at px py
    · left
      rcases h with h|h
      · exact mul_left_cancel₀ h py
      · exact mul_left_cancel₀ h px
    · have e : (x-y)*(z-w)=0 := by linarith
      rcases mul_eq_zero.mp e with h|h
      · have a := sub_eq_zero.mp h
        subst y
        exact Or.inr ⟨rfl, by linarith⟩
      · exact Or.inl (sub_eq_zero.mp h)
  · rintro (rfl | ⟨rfl,e⟩)
    · exact Or.inl ⟨rfl,rfl⟩
    · have hx := h.elim id id
      exact Or.inr ⟨cross x z w hx e, (cross x w z hx (by linarith)).symm⟩

lemma symmetry (A : Set ℝ) (f : ℝ → ℝ → ℝ) :
    symmetricDrawing A f ↔ ∀ x ∈ A, ∀ y ∈ A, f x y = f y x := by
  constructor
  · intro h x hx y hy
    have e := h x hx y hy
    rw [reflected] at e
    by_cases eq : x = y
    · rw [eq]
    have hn : y ≠ 0 ∨ x ≠ 0 := by by_contra! H; exact eq (H.2.trans H.1.symm)
    exact ((detect _ _ _ _ hn).mp e).resolve_right (fun k => eq k.1.symm)
  · intro h x hx y hy
    rw [reflected, h x hx y hy]

lemma pencilLaw (A : Set ℝ) (f : ℝ → ℝ → ℝ) (ha : 1 ∈ A) :
    symmetricDrawing A f ∧ pencils A f ↔
      ∃ c : ℝ, ∀ x ∈ A, ∀ y ∈ A, (x ≠ 0 ∨ y ≠ 0) → f x y = c*x*y := by
  rw [symmetry]
  constructor
  · rintro ⟨hs,hp⟩
    have e (x) (hx : x ∈ A) (y) (hy : y ∈ A) (ny : y ≠ 0) : f x y = x * f 1 y := by
      obtain ⟨u,v,h,hall⟩ := hp y hy ny
      have h1 := hall 1 ha
      have nz : u-y*v ≠ 0 := by
        intro z
        have ez := sub_eq_zero.mp z
        rw [ez] at h1
        have hz : y*v=0 := by linarith
        exact h.elim (fun hu => hu (ez.trans hz)) (fun hv => hv ((mul_eq_zero.mp hz).resolve_left ny))
      apply mul_left_cancel₀ nz
      linear_combination hall x hx - x*h1
    refine ⟨f 1 1, ?_⟩
    intro x hx y hy hn
    by_cases q : y = 0
    · subst y
      rw [hs x hx 0 hy, e 0 hy x hx (hn.resolve_right (by simp))]
      ring
    · rw [e x hx y hy q, hs 1 ha y hy, e y hy 1 ha one_ne_zero]
      ring
  · rintro ⟨c,h⟩
    constructor
    · intro x hx y hy
      by_cases hn : x ≠ 0 ∨ y ≠ 0
      · rw [h x hx y hy hn, h y hy x hx hn.symm]
        ring
      · push Not at hn
        rw [hn.1, hn.2]
    · intro y hy ny
      refine ⟨c*y^2,c*y-1,?_,?_⟩
      · by_cases hc : c = 0
        · right; simp [hc]
        · left; exact mul_ne_zero hc (pow_ne_zero _ ny)
      · intro x hx
        rw [h x hx y hy (Or.inr ny)]
        ring

end OMA.S_mo_308250

namespace OMA.S_mo_308250

lemma linesDistinct (a b c d n : ℕ) (hn : 0 < n) (hb : 0 < b) (hd : 0 < d)
    (ab : a*b=n) (cd : c*d=n) (eq : toX a b n = toX c d n) : b=d := by
  have k : ((a : ℝ), (b : ℝ)) ∈ toX a b n := by
    simp only [toX, Set.mem_ofPred_eq]
    ring
  rw [eq] at k
  simp only [toX, Set.mem_ofPred_eq] at k
  have h1 : (a:ℝ)*b=n := by exact_mod_cast ab
  have h2 : (c:ℝ)*d=n := by exact_mod_cast cd
  have e : ((b:ℝ)-d)*(b*d-(b+d : ℝ)) * n = 0 := by
    linear_combination (b:ℝ)*d*k - (d:ℝ)^2*h1 + (b:ℝ)^2*h2
  have e' := (mul_eq_zero.mp e).resolve_right (by positivity)
  rcases mul_eq_zero.mp e' with e'|e'
  · exact_mod_cast sub_eq_zero.mp e'
  have he : b*d = b+d := by exact_mod_cast sub_eq_zero.mp e'
  have bp : 1 < b := by
    by_contra! h
    rw [show b=1 by omega,one_mul] at he
    omega
  have dp : 1 < d := by
    by_contra! h
    rw [show d=1 by omega,mul_one] at he
    omega
  have h : (b-1)*(d-1)=1 := by
    rw [Nat.mul_sub, Nat.sub_mul, mul_one, one_mul, he]
    omega
  have h1 := Nat.eq_one_of_dvd_one (show b-1 ∣ 1 from (dvd_mul_right (b-1) (d-1)).trans (dvd_of_eq h))
  have h2 := Nat.eq_one_of_dvd_one (show d-1 ∣ 1 from (dvd_mul_left (d-1) (b-1)).trans (dvd_of_eq h))
  omega

lemma card (n : ℕ) : (atProduct n).ncard = n.divisors.card := by
  let g : ℕ → Set (ℝ × ℝ) := fun d => toX (n/d : ℕ) d n
  have hg : atProduct n = g '' (n.divisors : Set ℕ) := by
    ext L
    constructor
    · rintro ⟨a,b,ha,hb,h,rfl⟩
      subst n
      refine ⟨b, Nat.mem_divisors.mpr ⟨dvd_mul_left b a, by positivity⟩, ?_⟩
      simp [g, Nat.mul_div_cancel _ hb]
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨hd,hn⟩ := Nat.mem_divisors.mp hb
      have hp := Nat.div_mul_cancel hd
      exact ⟨n/b,b, Nat.pos_of_ne_zero (fun h => hn (hp.symm.trans (by rw [h,zero_mul]))),
        Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn), hp, rfl⟩
  have inj : Set.InjOn g (n.divisors : Set ℕ) := by
    intro b hb d hd eq
    obtain ⟨b',hn⟩ := Nat.mem_divisors.mp hb
    have d' := (Nat.mem_divisors.mp hd).1
    have h := Nat.pos_of_ne_zero hn
    exact linesDistinct _ b _ d n h (Nat.pos_of_dvd_of_pos b' h) (Nat.pos_of_dvd_of_pos d' h)
      (Nat.div_mul_cancel b') (Nat.div_mul_cancel d') eq
  rw [hg, inj.ncard_image, Set.ncard_coe_finset]

lemma isPrime (n : ℕ) : n.divisors.card = 2 ↔ n.Prime := by
  constructor
  · intro h
    have h0 : n ≠ 0 := by rintro rfl; simp at h
    have h1 : n ≠ 1 := by rintro rfl; simp at h
    have e : ({1,n} : Finset ℕ) = n.divisors := by
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        apply Nat.mem_divisors.mpr
        rcases hk with rfl|rfl <;> simp_all
      · simp [h, Ne.symm h1]
    apply Nat.prime_def_lt.mpr
    refine ⟨by omega, fun k hk hd => ?_⟩
    have hm := Nat.mem_divisors.mpr ⟨hd,h0⟩
    rw [← e] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    omega
  · intro h
    rw [h.divisors]
    simp [Ne.symm h.ne_one]

end OMA.S_mo_308250

open OMA.S_mo_308250

theorem OMA.solution : type_of% @OMA.S_mo_308250.main := by
  refine ⟨detect, ?_, fun A f => ⟨symmetry A f,pencilLaw A f⟩, ?_, ?_⟩
  · intro x y z w hz
    simp only [toX, Set.mem_ofPred_eq, mul_zero, zero_add, eq_div_iff (sub_ne_zero.mpr hz)]
    constructor <;> intro h <;> linarith
  · intro x y
    simp [toX, toY]
  · intro n
    exact ⟨card n, (card n) ▸ isPrime n⟩
