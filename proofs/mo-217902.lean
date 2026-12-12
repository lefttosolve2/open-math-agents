import OMAStatements.S_mo_217902
import Mathlib

-- Problem: mo-217902
-- Upstream: https://mathoverflow.net/questions/217902
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_217902
open OMA.S_mo_217902
variable {R : Type} [CommRing R]

lemma whole : principalIdeal (1 : R) = ⊤ := by
  exact top_unique fun x _ => ⟨x, (mul_one x).symm⟩

lemma inside (O : Subring R) {x : R} (h : x ∈ orderConductor O) : x ∈ O := by
  simpa using h 1

lemma transfer (O : Subring R) (x y : R)
    (h : Ideal.Quotient.mk (orderConductor O) x = Ideal.Quotient.mk (orderConductor O) y)
    (hx : ∃ u : Rˣ, (u : R) * x ∈ O) : ∃ u : Rˣ, (u : R) * y ∈ O := by
  obtain ⟨u, hu⟩ := hx
  refine ⟨u, ?_⟩
  have hd := Ideal.Quotient.eq.mp h
  have ht := O.sub_mem hu (inside O ((orderConductor O).mul_mem_left (u : R) hd))
  rwa [mul_sub, sub_sub_cancel] at ht

lemma congrOne (I : Ideal R) (x : R) :
    Ideal.Quotient.mk I x = 1 ↔ x - 1 ∈ I := by
  rw [← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]

lemma defining (O : Subring R) : IsDefiningModulus O (orderConductor O) := by
  intro x _ h
  apply transfer O 1 x ((map_one _).trans h.symm)
  exact ⟨1, by simp⟩

lemma trivialMod (O : Subring R) :
    IsDefiningModulus O (principalIdeal (1 : R)) ↔
      ∀ x : R, IsUnit (Ideal.Quotient.mk (orderConductor O) x) →
        ∃ u : Rˣ, (u : R) * x ∈ O := by
  rw [whole]
  exact ⟨fun h x hx => h x hx ((congrOne _ _).mpr trivial), fun h x hx _ => h x hx⟩

lemma coords (f : ℤ) (z : GaussInt) :
    z ∈ principalIdeal (⟨f, 0⟩ : GaussInt) ↔ f ∣ z.re ∧ f ∣ z.im := by
  constructor
  · rintro ⟨w, rfl⟩
    change f ∣ w.re * f - w.im * 0 ∧ f ∣ w.re * 0 + w.im * f
    simp
  · obtain ⟨a,b⟩ := z
    rintro ⟨⟨r, hr⟩, ⟨s, hs⟩⟩
    refine ⟨⟨r,s⟩, ?_⟩
    change a = f * r at hr
    change b = f * s at hs
    change GaussInt.mk a b = ⟨r * f - s * 0, r * 0 + s * f⟩
    simp [hr, hs, mul_comm]

lemma gaussianConductor (f : ℕ) :
    orderConductor (gaussOrder f) = principalIdeal (⟨f, 0⟩ : GaussInt) := by
  ext z
  rw [coords]
  constructor
  · intro h
    refine ⟨?_, inside _ h⟩
    have hh : (f : ℤ) ∣ z.re * 1 + z.im * 0 := h ⟨0,1⟩
    simpa using hh
  · rintro ⟨ha,hb⟩ w
    exact dvd_add (dvd_mul_of_dvd_left ha w.im) (dvd_mul_of_dvd_left hb w.re)

lemma normUnit (a b c d : ℤ) (h : a*c - b*d = 1) (k : a*d + b*c = 0) :
    a*a + b*b = 1 := by
  apply Int.eq_one_of_mul_eq_one_right (b := c*c + d*d) (by nlinarith)
  calc
    _ = (a*c - b*d)^2 + (a*d + b*c)^2 := by ring
    _ = 1 := by rw [h,k]; norm_num

lemma rotate (f : ℕ) (z : GaussInt) :
    (∃ u : GaussIntˣ, (u : GaussInt) * z ∈ gaussOrder f) ↔
      ((f : ℤ) ∣ z.re ∨ (f : ℤ) ∣ z.im) := by
  constructor
  · rintro ⟨⟨⟨a,b⟩,⟨c,d⟩,h,_⟩, hu⟩
    have hn := normUnit a b c d (congrArg GaussInt.re h) (congrArg GaussInt.im h)
    change (f : ℤ) ∣ a*z.im + b*z.re at hu
    have ha : -1 ≤ a ∧ a ≤ 1 := by constructor <;> nlinarith
    have hb : -1 ≤ b ∧ b ≤ 1 := by constructor <;> nlinarith
    obtain ⟨hal,hau⟩ := ha
    obtain ⟨hbl,hbu⟩ := hb
    interval_cases a <;> interval_cases b <;> norm_num at hu hn <;> tauto
  · rintro (ha|hb)
    · refine ⟨⟨⟨0,1⟩, ⟨0,-1⟩, rfl, rfl⟩, ?_⟩
      change (f : ℤ) ∣ 0*z.im + 1*z.re
      simpa using ha
    · exact ⟨1, by rw [Units.val_one, one_mul]; exact hb⟩

lemma product (f : ℕ) (a b c d : ℤ) :
    Ideal.Quotient.mk (orderConductor (gaussOrder f)) (⟨a,b⟩ : GaussInt) *
      Ideal.Quotient.mk (orderConductor (gaussOrder f)) (⟨c,d⟩ : GaussInt) = 1 ↔
      (f : ℤ) ∣ a*c - b*d - 1 ∧ (f : ℤ) ∣ a*d + b*c := by
  rw [← map_mul, congrOne, gaussianConductor, coords]
  change (_ ∣ a*c - b*d - 1 ∧ _ ∣ a*d + b*c - 0) ↔ _
  rw [sub_zero]

lemma test (f : ℕ) (h : IsDefiningModulus (gaussOrder f) (principalIdeal 1))
    (a b c d : ℤ) (hr : (f : ℤ) ∣ a*c - b*d - 1) (hi : (f : ℤ) ∣ a*d + b*c) :
    (f : ℤ) ∣ a ∨ (f : ℤ) ∣ b := by
  have he := (product f a b c d).mpr ⟨hr, hi⟩
  exact (rotate f ⟨a,b⟩).mp ((trivialMod _).mp h _ ⟨⟨_, _, he, (mul_comm _ _).trans he⟩, rfl⟩)

lemma small (f : ℕ) (hf : 1 ≤ f)
    (h : IsDefiningModulus (gaussOrder f) (principalIdeal 1)) : f = 1 ∨ f = 2 := by
  by_contra hn
  have nd (x : ℤ) (hp : 0 < x) (hl : x < f) : ¬ (f : ℤ) ∣ x :=
    fun hd => (not_le.mpr hl) (Int.le_of_dvd hp hd)
  have no := nd 1 (by decide) (by omega)
  by_cases ho : f % 2 = 1
  · let k : ℤ := f / (2 : ℤ) + 1
    have hh := test f h 1 1 k (-k) ⟨1, by dsimp [k]; omega⟩ ⟨0, by ring⟩
    exact hh.elim no no
  let m := (f : ℤ) / 2
  have hm : (f : ℤ) = 2*m := by dsimp [m]; omega
  have nm := nd m (by omega) (by omega)
  by_cases he : m % 2 = 0
  · have hh := test f h 1 m 1 (-m) ⟨m/2, by
      rw [hm]
      have eq : 2 * (m / 2) = m := by omega
      linear_combination -m * eq⟩ ⟨0, by ring⟩
    exact hh.elim no nm
  · let t := m / 2
    have ht : m = 2*t+1 := by dsimp [t]; omega
    have hh := test f h m 2 m (2*t*(t+1)) ⟨0, by rw [ht]; ring⟩
      ⟨t*(t+1)+1, by rw [hm]; ring⟩
    exact hh.elim nm (nd 2 (by decide) (by omega))

lemma two : IsDefiningModulus (gaussOrder 2) (principalIdeal 1) := by
  apply (trivialMod _).mpr
  rintro ⟨a,b⟩ hu
  obtain ⟨y,hy⟩ := hu.exists_right_inv
  obtain ⟨⟨c,d⟩,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨hr,hi⟩ := (product 2 a b c d).mp hy
  apply (rotate _ _).mpr
  change (2 : ℤ) ∣ a ∨ (2 : ℤ) ∣ b
  norm_num at hr hi
  by_contra hn
  have ha : a = 2*(a/2)+1 := by omega
  have hb : b = 2*(b/2)+1 := by omega
  rw [ha,hb] at hr hi
  ring_nf at hr hi
  omega

lemma proper (f : ℕ) (hf : 1 < f) :
    principalIdeal (⟨f,0⟩ : GaussInt) ≠ principalIdeal 1 := by
  intro h
  rw [whole] at h
  have hh : (1 : GaussInt) ∈ principalIdeal (⟨f,0⟩ : GaussInt) := h.symm ▸
    (show (1 : GaussInt) ∈ (⊤ : Ideal GaussInt) from trivial)
  have hd : (f : ℤ) ∣ 1 := ((coords _ _).mp hh).1
  have := Int.le_of_dvd (by decide : (0 : ℤ) < 1) hd
  omega

lemma maximal : IsMaximalIdeal (principalIdeal (⟨3,0⟩ : GaussInt)) := by
  refine ⟨proper 3 (by decide), ?_⟩
  intro J hJ
  by_cases h : J ≤ principalIdeal (⟨3,0⟩ : GaussInt)
  · exact Or.inl (le_antisymm h hJ)
  right
  obtain ⟨⟨a,b⟩,hz,hn⟩ := Set.not_subset.mp h
  change (⟨a,b⟩ : GaussInt) ∉ principalIdeal (⟨3,0⟩ : GaussInt) at hn
  rw [coords] at hn
  change ¬ ((3 : ℤ) ∣ a ∧ (3 : ℤ) ∣ b) at hn
  have finiteFact : ∀ x y : ZMod 3, ¬ (x = 0 ∧ y = 0) →
      (x*x+y*y)*(x*x+y*y) - 1 = 0 := by decide
  have hd : (3 : ℤ) ∣ (a*a+b*b)*(a*a+b*b) - 1 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp
    push_cast
    apply finiteFact
    simpa only [ZMod.intCast_zmod_eq_zero_iff_dvd, Nat.cast_ofNat] using hn
  let n := a*a+b*b
  let w : GaussInt := ⟨a*n,-b*n⟩
  have hw := J.mul_mem_left w hz
  have hs : w * (⟨a,b⟩ : GaussInt) - 1 ∈ J := by
    apply hJ
    rw [coords]
    change (3 : ℤ) ∣ a*n*a - -b*n*b - 1 ∧ (3 : ℤ) ∣ a*n*b + -b*n*a - 0
    constructor
    · convert hd using 1
      dsimp [n]
      ring
    · exact ⟨0, by ring⟩
  rw [whole]
  have hone : (1 : GaussInt) ∈ J := by simpa using J.sub_mem hw hs
  apply top_unique
  intro x _
  simpa using J.mul_mem_left x hone

end OMA.Aux_mo_217902

open OMA.S_mo_217902 OMA.Aux_mo_217902 in
theorem OMA.solution : type_of% @OMA.S_mo_217902.main := by
  refine ⟨?_, ?_, ?_, ⟨?_, two⟩, maximal, ?_⟩
  · intro R _ O
    refine ⟨?_, ?_, ?_⟩
    · intro I
      exact ⟨fun h _ hx => inside O (h hx),
        fun h x hx r => h _ (I.mul_mem_right r hx)⟩
    · rw [whole]
      constructor
      · intro h r
        apply inside O
        rw [h]
        trivial
      · exact fun h => top_unique fun _ _ _ => h _
    · intro x y he
      exact ⟨transfer O x y he, transfer O y x he.symm⟩
  · intro R _ O
    refine ⟨defining O, ?_, trivialMod O⟩
    intro I J hj hi x hx he
    exact hi x hx ((congrOne I x).mpr (hj ((congrOne J x).mp he)))
  · intro f hf
    refine ⟨gaussianConductor f, rotate f, small f hf, ?_⟩
    rintro (rfl|rfl)
    · apply (trivialMod _).mpr
      intro z _
      exact (rotate _ _).mpr (Or.inl (by simp))
    · exact two
  · rw [gaussianConductor]
    exact proper 2 (by decide)
  · intro M hm
    constructor
    · intro h
      rw [gaussianConductor] at hm ⊢
      rcases maximal.2 M hm with he|he
      · exact he
      · rw [he] at h
        have := small 3 (by decide) h
        omega
    · rintro rfl
      exact defining _
