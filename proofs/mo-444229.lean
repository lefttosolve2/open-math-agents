import OMAStatements.S_mo_444229
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Index

open OMA.S_mo_444229

namespace OMA.P_mo_444229

variable {m p n : ℕ}

def translations (H : Subgroup (UpperTri m)) : AddSubgroup (ZMod m) where
  carrier := {b | unip m b ∈ H}
  zero_mem' := H.one_mem
  add_mem' := by
    intro a b ha hb
    have h : unip m a * unip m b = unip m (a+b) := by
      refine congrArg₂ UpperTri.mk (one_mul _) ?_
      change (1 : ZMod m) * b + a = a + b
      simp [add_comm]
    change unip m (a+b) ∈ H
    rw [← h]
    exact H.mul_mem ha hb
  neg_mem' := by
    intro a ha
    have h : (unip m a)⁻¹ = unip m (-a) := by
      apply congrArg (UpperTri.mk 1)
      change -((1 : ZMod m) * a) = -a
      simp
    change unip m (-a) ∈ H
    rw [← h]
    exact H.inv_mem ha

lemma mem_multiples {d b : ZMod m} :
    b ∈ AddSubgroup.zmultiples d ↔ d ∣ b := by
  rw [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(z : ZMod m), by rw [zsmul_eq_mul, mul_comm]⟩
  · rintro ⟨z, rfl⟩
    exact ⟨ZMod.cast z, by rw [zsmul_eq_mul, ZMod.intCast_zmod_cast, mul_comm]⟩

lemma find_exponent (hp : p.Prime) (H : Subgroup (UpperTri (p^n))) :
    ∃ k ≤ n, ∀ b : ZMod (p^n), unip (p^n) b ∈ H ↔ (↑(p^k) : ZMod (p^n)) ∣ b := by
  let K := (translations H).comap (Int.castAddHom (ZMod (p^n)))
  obtain ⟨d, hd⟩ := (K.isAddCyclic_iff_exists_zmultiples_eq_top).mp inferInstance
  have hd' : AddSubgroup.zmultiples (d.natAbs : ℤ) = K := by
    rwa [Int.zmultiples_natAbs]
  have hm : (↑(p^n) : ℤ) ∈ K := by
    change unip (p^n) (((p^n : ℕ) : ℤ) : ZMod (p^n)) ∈ H
    rw [Int.cast_natCast, ZMod.natCast_self]
    exact H.one_mem
  rw [← hd', Int.mem_zmultiples_iff, Int.natCast_dvd_natCast] at hm
  obtain ⟨k, hk, he⟩ := (Nat.dvd_prime_pow hp).mp hm
  refine ⟨k, hk, fun b => ?_⟩
  have hmem : ZMod.cast b ∈ K ↔ unip (p^n) b ∈ H := by
    change unip (p^n) ((ZMod.cast b : ℤ) : ZMod (p^n)) ∈ H ↔ _
    rw [ZMod.intCast_zmod_cast]
  rw [← hmem, ← hd', he, Int.mem_zmultiples_iff]
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨(z : ZMod (p^n)), ?_⟩
    simpa only [ZMod.intCast_zmod_cast, Int.cast_mul, Int.cast_natCast] using
      congrArg (fun x : ℤ => (x : ZMod (p^n))) hz
  · rintro ⟨z, hz⟩
    have hz' : (((ZMod.cast b : ℤ) - (p^k : ℕ) * (ZMod.cast z : ℤ) : ℤ) : ZMod (p^n)) = 0 := by
      push_cast
      simpa only [ZMod.intCast_zmod_cast, Nat.cast_pow, sub_eq_zero] using hz
    exact (dvd_sub_left (dvd_mul_right _ _)).mp
      ((Int.natCast_dvd_natCast.mpr (pow_dvd_pow p hk)).trans
        ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz'))

lemma card_multiples (hp : p.Prime) {k : ℕ} (hk : k ≤ n) :
    Nat.card (AddSubgroup.zmultiples (↑(p^k) : ZMod (p^n))) = p^(n-k) := by
  rw [Nat.card_zmultiples, ZMod.addOrderOf_coe _ (pow_ne_zero _ hp.ne_zero),
    Nat.gcd_eq_right (pow_dvd_pow p hk)]
  have he : p^n = p^(n-k) * p^k := by rw [← pow_add, Nat.sub_add_cancel hk]
  nth_rw 1 [he]
  exact Nat.mul_div_cancel _ (pow_pos hp.pos _)

lemma unique_exponent (hp : p.Prime) {k j : ℕ} (hk : k ≤ n) (hj : j ≤ n)
    (h : ∀ b : ZMod (p^n), (↑(p^k) : ZMod (p^n)) ∣ b ↔ (↑(p^j) : ZMod (p^n)) ∣ b) :
    j = k := by
  have he : AddSubgroup.zmultiples (↑(p^k) : ZMod (p^n)) =
      AddSubgroup.zmultiples (↑(p^j) : ZMod (p^n)) := by
    ext b
    simpa only [mem_multiples] using h b
  have hpow : p^(n-k) = p^(n-j) := by
    rw [← card_multiples hp hk, ← card_multiples hp hj, he]
  have := Nat.pow_right_injective hp.two_le hpow
  omega

lemma card_subgroup (hp : p.Prime) (hn : 1 ≤ n) {H : Subgroup (UpperTri (p^n))}
    (hs : ∀ a : (ZMod (p^n))ˣ, ∃ g ∈ H, diagProj _ g = a)
    {k : ℕ} (hk : k ≤ n)
    (ht : ∀ b : ZMod (p^n), unip _ b ∈ H ↔ (↑(p^k) : ZMod (p^n)) ∣ b) :
    Nat.card H = p^(2*n-k-1) * (p-1) := by
  letI : NeZero (p^n) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let f := (diagProj (p^n)).comp H.subtype
  have hf : Function.Surjective f := by
    intro a
    obtain ⟨g, hg, ha⟩ := hs a
    exact ⟨⟨g,hg⟩, ha⟩
  let e : f.ker ≃ AddSubgroup.zmultiples (↑(p^k) : ZMod (p^n)) :=
    { toFun := fun ⟨⟨⟨a,b⟩, hg⟩, ha⟩ =>
        ⟨b, mem_multiples.mpr ((ht b).mp (by
          change a = 1 at ha
          subst a
          exact hg))⟩
      invFun := fun b => ⟨⟨unip _ b, (ht b).mpr (mem_multiples.mp b.property)⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨⟨a,b⟩, hg⟩, ha⟩
        change a = 1 at ha
        subst a
        rfl
      right_inv := fun _ => rfl }
  rw [← f.ker.card_mul_index, Subgroup.index_ker, f.range_eq_top.mpr hf, Subgroup.card_top,
    Nat.card_congr e, card_multiples hp hk, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
    Nat.totient_prime_pow hp hn, ← Nat.mul_assoc, ← pow_add]
  congr 2
  omega

lemma translate_eq (H : Subgroup (UpperTri m)) (g h : UpperTri m) (hd : g.diag = h.diag)
    (hh : h ∈ H) : unip m (g.entry - h.entry) ∈ H ↔ g ∈ H := by
  have he : unip m (g.entry - h.entry) * h = g := by
    cases g
    cases h
    refine congrArg₂ UpperTri.mk ?_ ?_
    · exact (one_mul _).trans hd.symm
    · change (1 : ZMod m) * _ + (_ - _) = _
      rw [one_mul, add_sub_cancel]
  constructor
  · intro ht
    exact he ▸ H.mul_mem ht hh
  · intro hg
    have he' : g * h⁻¹ = unip m (g.entry - h.entry) :=
      calc
        _ = (unip m (g.entry - h.entry) * h) * h⁻¹ :=
          congrArg (· * h⁻¹) he.symm
        _ = _ := mul_inv_cancel_right _ _
    exact he' ▸ H.mul_mem hg (H.inv_mem hh)

lemma conj_entry (c g : UpperTri m) :
    (c * g * c⁻¹).entry = (c.diag : ZMod m) * g.entry + (1 - (g.diag : ZMod m)) * c.entry := by
  change (↑(c.diag * g.diag) : ZMod m) * (-((↑(c.diag⁻¹) : ZMod m) * c.entry)) +
    ((c.diag : ZMod m) * g.entry + c.entry) = _
  have hi : (c.diag : ZMod m) * (↑(c.diag⁻¹) : ZMod m) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  rw [Units.val_mul]
  calc
    _ = -(((c.diag : ZMod m) * (↑(c.diag⁻¹) : ZMod m)) * (g.diag : ZMod m) * c.entry) +
        ((c.diag : ZMod m) * g.entry + c.entry) := by ring
    _ = _ := by rw [hi]; ring

lemma conj_unip (c : ZMod m) (b : ZMod m) : unip m c * unip m b * (unip m c)⁻¹ = unip m b := by
  refine congrArg₂ UpperTri.mk ?_ ?_
  · change (1 : (ZMod m)ˣ) * 1 * 1⁻¹ = 1
    simp
  · change (unip m c * unip m b * (unip m c)⁻¹).entry = b
    rw [conj_entry]
    change (1 : ZMod m) * b + (1 - 1) * c = b
    simp

lemma odd_conj (hp : p.Prime) (h2 : p ≠ 2) (hn : 1 ≤ n) {H : Subgroup (UpperTri (p^n))}
    (hs : ∀ a : (ZMod (p^n))ˣ, ∃ g ∈ H, diagProj _ g = a) {k : ℕ}
    (ht : ∀ b : ZMod (p^n), unip _ b ∈ H ↔ (↑(p^k) : ZMod (p^n)) ∣ b) :
    ∃ u : ZMod (p^n), ∀ g : UpperTri (p^n),
      unip _ u * g * (unip _ u)⁻¹ ∈ canonicalSubgroup p n k ↔ g ∈ H := by
  obtain ⟨⟨a,t⟩, hh, ha⟩ := hs (-1)
  change a = -1 at ha
  subst a
  have hunit : IsUnit (2 : ZMod (p^n)) := by
    rw [← Nat.cast_ofNat, ZMod.isUnit_natCast_iff_not_dvd_pow hp hn]
    exact fun h => h2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one)
  obtain ⟨v, hv⟩ := (hunit.dvd : (2 : ZMod (p^n)) ∣ t)
  let u := -v
  let d : ZMod (p^n) := ↑(p^k)
  have hformula (g : UpperTri (p^n)) :
      unip _ u * g * (unip _ u)⁻¹ ∈ canonicalSubgroup p n k ↔
        d ∣ g.entry + (1 - (g.diag : ZMod (p^n))) * u := by
    change (d ∣ (unip _ u * g * (unip _ u)⁻¹).entry) ↔ _
    rw [conj_entry]
    simp [unip]
  have hforward (g : UpperTri (p^n)) (hg : g ∈ H) :
      d ∣ g.entry + (1 - (g.diag : ZMod (p^n))) * u := by
    let h : UpperTri (p^n) := ⟨-1,t⟩
    have hd : (g * h).diag = (h * g).diag := mul_comm _ _
    have hdvd := (ht _).mp ((translate_eq H (g*h) (h*g) hd (H.mul_mem hh hg)).mpr (H.mul_mem hg hh))
    change d ∣ (g.diag : ZMod (p^n))*t + g.entry - ((-1 : ZMod (p^n))*g.entry+t) at hdvd
    rw [hv] at hdvd
    have he : (g.diag : ZMod (p^n))*(2*v) + g.entry - (-1*g.entry+2*v) =
        2 * (g.entry + (1 - (g.diag : ZMod (p^n))) * u) := by dsimp [u]; ring
    rw [he] at hdvd
    exact (hunit.dvd_mul_left).mp hdvd
  refine ⟨u, fun g => (hformula g).trans ⟨fun h => ?_, hforward g⟩⟩
  obtain ⟨g', hg', he⟩ := hs g.diag
  change g'.diag = g.diag at he
  have hdvd := dvd_sub h (hforward g' hg')
  rw [he, add_sub_add_right_eq_sub] at hdvd
  exact (translate_eq H g g' he.symm hg').mp ((ht _).mpr hdvd)

lemma diagonal_mem (a : (ZMod (p^n))ˣ) (k : ℕ) :
    ⟨a, 0⟩ ∈ canonicalSubgroup p n k := dvd_zero _

lemma diagonal_surj (k : ℕ) (a : (ZMod (p^n))ˣ) :
    ∃ g ∈ canonicalSubgroup p n k, diagProj _ g = a :=
  ⟨⟨a,0⟩, diagonal_mem a k, rfl⟩

lemma units_four (a : (ZMod 4)ˣ) : a = 1 ∨ a = -1 := by
  exact (by decide +kernel : ∀ a : (ZMod 4)ˣ, a = 1 ∨ a = -1) a

lemma odd_four (a : (ZMod 4)ˣ) (u z : ZMod 4) :
    (a : ZMod 4) + 2*u ≠ 2*z := by
  exact (by decide +kernel : ∀ (a : (ZMod 4)ˣ) (u z : ZMod 4), (a : ZMod 4) + 2*u ≠ 2*z) a u z

lemma twist_surj (a : (ZMod 4)ˣ) : ∃ g ∈ twistedSubgroup2, diagProj _ g = a := by
  rcases units_four a with rfl | rfl
  · exact ⟨⟨1,0⟩, Or.inl ⟨rfl,rfl⟩, rfl⟩
  · exact ⟨⟨-1,1⟩, Or.inr ⟨rfl,rfl⟩, rfl⟩

lemma twist_inj : Function.Injective ((diagProj 4).comp twistedSubgroup2.subtype) := by
  rintro ⟨⟨a,b⟩,h⟩ ⟨⟨c,d⟩,h'⟩ he
  change a = c at he
  subst c
  change (a = 1 ∧ b = 0) ∨ (a = -1 ∧ b = 1) at h
  change (a = 1 ∧ d = 0) ∨ (a = -1 ∧ d = 1) at h'
  have hn : (1 : (ZMod 4)ˣ) ≠ -1 := by decide
  rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases h' with ⟨ha,rfl⟩ | ⟨ha,rfl⟩
  · rfl
  · exact (hn ha).elim
  · exact (hn ha.symm).elim
  · rfl

end OMA.P_mo_444229

open OMA.P_mo_444229

theorem OMA.solution : type_of% @OMA.S_mo_444229.main := by
  refine ⟨?_, ?_, ?_, twist_surj, ?_, ?_⟩
  · intro p n hp hn H hs
    obtain ⟨k, hk, ht⟩ := find_exponent hp H
    have hc := card_subgroup hp hn hs hk ht
    refine ⟨⟨k, ⟨hk, ht⟩, fun j ⟨hj, hjt⟩ => unique_exponent hp hk hj
      (fun b => (ht b).symm.trans (hjt b))⟩, fun _ => card_subgroup hp hn hs, ?_, ?_⟩
    · rintro ⟨b, hb, hH⟩
      have hkn : k ≠ n := by
        intro he
        subst k
        exact hb (zero_dvd_iff.mp (by simpa only [ZMod.natCast_self] using (ht b).mp hH))
      rw [hc]
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hp.pos (by omega))
    · rintro rfl
      rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
      · right
        simpa using hc
      · left
        simpa using hc
  · intro p n hp h2 hn H hs
    obtain ⟨k, hk, ht⟩ := find_exponent hp H
    refine ⟨k, ⟨hk, odd_conj hp h2 hn hs ht⟩, ?_⟩
    rintro j ⟨hj, u, hu⟩
    apply unique_exponent hp hk hj
    intro b
    rw [← ht, ← hu, conj_unip]
    rfl
  · intro p n hp hn
    have hc (k : ℕ) (hk : k ≤ n) := card_subgroup hp hn (diagonal_surj k) hk (fun _ => Iff.rfl)
    refine ⟨fun k hk => ⟨fun a => diagonal_mem a k, diagonal_surj k, hc k hk⟩, ?_, ?_⟩
    · refine ⟨↑(p^(n-1)), ?_, dvd_rfl⟩
      rw [ne_eq, ZMod.natCast_eq_zero_iff, Nat.pow_dvd_pow_iff_le_right hp.one_lt]
      omega
    · rw [hc _ (by omega)]
      congr 2
      omega
  · rw [Nat.card_congr (Equiv.ofBijective _ ⟨twist_inj, fun a => by
      obtain ⟨g,hg,he⟩ := twist_surj a
      exact ⟨⟨g,hg⟩,he⟩⟩), Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
    decide
  · intro k hk c h
    cases k with
    | zero =>
      have hf : c * unip 4 1 * c⁻¹ ∈ canonicalSubgroup 2 2 0 := by
        change (↑(2^0 : ℕ) : ZMod 4) ∣ _
        simp
      have hn : unip 4 1 ∉ twistedSubgroup2 := by
        change ¬ ((1 = (1 : (ZMod 4)ˣ) ∧ (1 : ZMod 4) = 0) ∨
          (1 = (-1 : (ZMod 4)ˣ) ∧ (1 : ZMod 4) = 1))
        decide
      exact hn ((h _).mp hf)
    | succ j =>
      let g : UpperTri 4 := ⟨-1,1⟩
      have hg : g ∈ twistedSubgroup2 := Or.inr ⟨rfl,rfl⟩
      have hd : (↑(2^(j+1) : ℕ) : ZMod 4) ∣ (c*g*c⁻¹).entry := (h g).mpr hg
      have htwo : (2 : ZMod 4) ∣ (↑(2^(j+1) : ℕ) : ZMod 4) := by
        push_cast
        exact dvd_pow_self _ (by omega)
      obtain ⟨z,hz⟩ := htwo.trans hd
      rw [conj_entry] at hz
      change (c.diag : ZMod 4)*1 + (1 - (-1))*c.entry = 2*z at hz
      exact odd_four c.diag c.entry z (by simpa only [mul_one, sub_neg_eq_add, one_add_one_eq_two] using hz)
