import OMAStatements.S_mo_360080
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_360080.main := by
  intro R _ a
  intro S Q f
  have hfa : ∀ r : R, f r = (algebraMap R S r, Ideal.Quotient.mk (Ideal.span {a}) r) :=
    fun r => rfl
  have hqa : Ideal.Quotient.mk (Ideal.span {a}) a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self a)
  refine ⟨?_, ?_⟩
  · intro T _ u v huv
    have hf : ∀ r : R, u (f r) = v (f r) := fun r => RingHom.congr_fun huv r
    obtain ⟨e, he⟩ : ∃ e : S × Q, e = (1, 0) := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g : S × Q, g = (IsLocalization.Away.invSelf a, 0) := ⟨_, rfl⟩
    have h1 : f a * g = e := by
      rw [hfa, hg, he]
      ext
      · simp [IsLocalization.Away.mul_invSelf]
      · simp
    have h2 : f a * e = f a := by
      rw [hfa, he]; ext <;> simp [hqa]
    have h3 : g * e = g := by
      rw [hg, he]; ext <;> simp
    have hα := hf a
    have eu : u e = u (f a) * u g := by rw [← map_mul, h1]
    have ev : v e = u (f a) * v g := by rw [hα, ← map_mul, h1]
    have au : u (f a) * u e = u (f a) := by rw [← map_mul, h2]
    have av : u (f a) * v e = u (f a) := by rw [hα, ← map_mul, h2]
    have bu : u g * u e = u g := by rw [← map_mul, h3]
    have bv : v g * v e = v g := by rw [← map_mul, h3]
    have hee : u e = v e := by
      have x1 : u e = v e * u e := by
        calc u e = u (f a) * u g := eu
          _ = (u (f a) * v e) * u g := by rw [av]
          _ = v e * (u (f a) * u g) := by ring
          _ = v e * u e := by rw [← eu]
      have x2 : v e = u e * v e := by
        calc v e = u (f a) * v g := ev
          _ = (u (f a) * u e) * v g := by rw [au]
          _ = u e * (u (f a) * v g) := by ring
          _ = u e * v e := by rw [← ev]
      rw [x1, mul_comm, ← x2]
    have hgg : u g = v g := by
      calc u g = u g * u e := bu.symm
        _ = u g * v e := by rw [hee]
        _ = u g * (u (f a) * v g) := by rw [← ev]
        _ = (u (f a) * u g) * v g := by ring
        _ = u e * v g := by rw [← eu]
        _ = v g * v e := by rw [hee, mul_comm]
        _ = v g := bv
    apply RingHom.ext
    rintro ⟨s, q⟩
    obtain ⟨n, r, hr⟩ := IsLocalization.Away.surj a s
    obtain ⟨r', rfl⟩ := Ideal.Quotient.mk_surjective q
    have key : ((s, Ideal.Quotient.mk (Ideal.span {a}) r') : S × Q)
        = f r * g ^ n * e + f r' * (1 - e) := by
      rw [hfa, hfa, hg, he]
      ext
      · simp
        rw [← hr, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow, mul_one]
      · simp
    rw [key]
    simp only [map_add, map_mul, map_pow, map_sub, map_one, hf, hee, hgg]
  · intro _ _ _ hsurj
    obtain ⟨r, hr⟩ := hsurj ((1 : S), (0 : Q))
    rw [hfa] at hr
    have hr1 : algebraMap R S r = 1 := congrArg Prod.fst hr
    have hr2 : Ideal.Quotient.mk (Ideal.span {a}) r = 0 := congrArg Prod.snd hr
    have hmem : r ∈ Ideal.span {a} := Ideal.Quotient.eq_zero_iff_mem.mp hr2
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton'.mp hmem
    have hna : ¬ IsUnit a := by
      intro ha
      have htop : Ideal.span {a} = ⊤ := Ideal.span_singleton_eq_top.mpr ha
      have hs : Subsingleton Q := Ideal.Quotient.subsingleton_iff.mpr htop
      exact not_subsingleton Q hs
    have hnr : ¬ IsUnit r := by
      intro h
      rw [← hb] at h
      exact hna (isUnit_of_mul_isUnit_right h)
    have hu : IsUnit (1 - r) := IsLocalRing.isUnit_one_sub_self_of_mem_nonunits r hnr
    have hrr : algebraMap R S r = algebraMap R S 1 := by rw [hr1, map_one]
    obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists (Submonoid.powers a) S).mp hrr
    obtain ⟨n, hn⟩ := c.2
    have hn' : a ^ n = (c : R) := hn
    have hz : a ^ n * (1 - r) = 0 := by
      rw [hn', mul_sub, hc, sub_self]
    have han : a ^ n = 0 := (hu.mul_left_eq_zero).mp hz
    have hunit : IsUnit (algebraMap R S a) := IsLocalization.Away.algebraMap_isUnit a
    have hunit' : IsUnit (algebraMap R S (a ^ n)) := by rw [map_pow]; exact hunit.pow n
    rw [han, map_zero] at hunit'
    exact not_isUnit_zero hunit'
