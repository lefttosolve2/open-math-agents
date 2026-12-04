import OMAStatements.S_mo_481541
import Mathlib

namespace OMA.MO481541

/-- The group `ℤ[1/3]` as a subgroup of `ℚ`. -/
def T : AddSubgroup ℚ where
  carrier := {y | ∃ k : ℕ, ∃ m : ℤ, y * 3 ^ k = m}
  zero_mem' := ⟨0, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨k1, m1, h1⟩ ⟨k2, m2, h2⟩
    refine ⟨k1 + k2, m1 * 3 ^ k2 + m2 * 3 ^ k1, ?_⟩
    push_cast
    rw [← h1, ← h2]; ring
  neg_mem' := by
    rintro a ⟨k, m, h⟩
    exact ⟨k, -m, by push_cast; rw [← h]; ring⟩

lemma int_mem_T (u : ℤ) : (u : ℚ) ∈ T := ⟨0, u, by simp⟩

/-- `ℤ ⊕ ℤ[1/3]` inside `ℚ²`. -/
def B : AddSubgroup (Fin 2 → ℚ) where
  carrier := {x | (∃ u : ℤ, x 0 = u) ∧ x 1 ∈ T}
  zero_mem' := ⟨⟨0, by simp⟩, T.zero_mem⟩
  add_mem' := by
    rintro a b ⟨⟨u1, h1⟩, t1⟩ ⟨⟨u2, h2⟩, t2⟩
    exact ⟨⟨u1 + u2, by simp [h1, h2]⟩, T.add_mem t1 t2⟩
  neg_mem' := by
    rintro a ⟨⟨u, h⟩, t⟩
    exact ⟨⟨-u, by simp [h]⟩, T.neg_mem t⟩

/-- `k ↦ (2k, k)`. -/
def f : ℤ →+ B where
  toFun k := ⟨![2 * (k : ℚ), (k : ℚ)], ⟨⟨2 * k, by simp⟩, int_mem_T k⟩⟩
  map_zero' := by apply Subtype.ext; funext i; fin_cases i <;> simp
  map_add' a b := by apply Subtype.ext; funext i; fin_cases i <;> simp [mul_add]

/-- `(u, v) ↦ u - 2 v`. -/
def g : B →+ T where
  toFun x := ⟨x.1 0 - 2 * x.1 1, by
    obtain ⟨⟨u, hu⟩, ht⟩ := x.2
    rw [hu]
    have h2 : (2 : ℚ) * x.1 1 = x.1 1 + x.1 1 := by ring
    rw [h2]
    exact T.sub_mem (int_mem_T u) (T.add_mem ht ht)⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' a b := by apply Subtype.ext; simp; ring

lemma g_val (x : B) : ((g x : T) : ℚ) = x.1 0 - 2 * x.1 1 := rfl

lemma f_val0 (k : ℤ) : (f k).1 0 = 2 * (k : ℚ) := rfl
lemma f_val1 (k : ℤ) : (f k).1 1 = (k : ℚ) := rfl

lemma f_inj : Function.Injective f := by
  intro a b h
  have h1 := congrArg (fun x : B => x.1 1) h
  simp only [f_val1] at h1
  exact_mod_cast h1

lemma odd3 (k : ℕ) : Odd ((3 : ℤ) ^ k) := Odd.pow (by decide)

lemma g_surj : Function.Surjective g := by
  rintro ⟨w, k, m, hw⟩
  obtain ⟨j, hj⟩ := odd3 k
  have hj' : (3 : ℚ) ^ k = 2 * j + 1 := by exact_mod_cast hj
  refine ⟨⟨![(m : ℚ), ((m : ℚ) - w) / 2], ⟨⟨m, by simp⟩, ⟨k, m * j, ?_⟩⟩⟩, ?_⟩
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
    push_cast
    rw [div_mul_eq_mul_div, sub_mul, hw, hj']; ring
  · apply Subtype.ext
    rw [g_val]
    simp
    ring

lemma range_eq : f.range = g.ker := by
  ext x
  constructor
  · rintro ⟨k, rfl⟩
    rw [AddMonoidHom.mem_ker]
    apply Subtype.ext
    rw [g_val, f_val0, f_val1]; simp
  · intro hx
    rw [AddMonoidHom.mem_ker] at hx
    have hx' : x.1 0 - 2 * x.1 1 = 0 := by
      have := congrArg Subtype.val hx
      rw [g_val] at this
      simpa using this
    obtain ⟨⟨u, hu⟩, k, m, hm⟩ := x.2
    have hq : (u : ℚ) * 3 ^ k = 2 * m := by
      rw [← hm, ← hu]
      have : x.1 0 = 2 * x.1 1 := by linarith
      rw [this]; ring
    have hz : u * 3 ^ k = 2 * m := by exact_mod_cast hq
    have hev : Even (u * 3 ^ k) := ⟨m, by rw [hz]; ring⟩
    rcases Int.even_mul.mp hev with h | h
    · obtain ⟨c, hc⟩ := h
      refine ⟨c, ?_⟩
      apply Subtype.ext
      funext i
      fin_cases i
      · show (f c).1 0 = x.1 0
        rw [f_val0, hu, hc]; push_cast; ring
      · show (f c).1 1 = x.1 1
        rw [f_val1]
        have : x.1 0 = 2 * x.1 1 := by linarith
        rw [hu, hc] at this
        push_cast at this
        linarith
    · exact absurd h (Int.not_even_iff_odd.mpr (odd3 k))

/-- `(u, v) ↦ (u, v)`. -/
def e : ℤ × T →+ B where
  toFun p := ⟨![(p.1 : ℚ), (p.2 : ℚ)], ⟨⟨p.1, by simp⟩, by simp⟩⟩
  map_zero' := by apply Subtype.ext; funext i; fin_cases i <;> simp
  map_add' a b := by apply Subtype.ext; funext i; fin_cases i <;> simp

lemma e_val0 (p : ℤ × T) : (e p).1 0 = (p.1 : ℚ) := rfl
lemma e_val1 (p : ℤ × T) : (e p).1 1 = (p.2 : ℚ) := rfl

lemma e_bij : Function.Bijective e := by
  constructor
  · intro p q h
    have h0 := congrArg (fun x : B => x.1 0) h
    have h1 := congrArg (fun x : B => x.1 1) h
    simp only [e_val0, e_val1] at h0 h1
    exact Prod.ext (by exact_mod_cast h0) (Subtype.ext h1)
  · intro x
    obtain ⟨⟨u, hu⟩, ht⟩ := x.2
    refine ⟨(u, ⟨x.1 1, ht⟩), ?_⟩
    apply Subtype.ext
    funext i
    fin_cases i
    · show (e _).1 0 = x.1 0
      rw [e_val0, hu]
    · show (e _).1 1 = x.1 1
      rw [e_val1]

lemma no_section (s : T →+ B) (hs : g.comp s = AddMonoidHom.id T) : False := by
  let one : T := ⟨1, ⟨0, 1, by simp⟩⟩
  obtain ⟨⟨u, hu⟩, k0, m0, hm0⟩ := (s one).2
  have key : ∀ k : ℕ, (3 : ℤ) ^ k ∣ u := by
    intro k
    let w : T := ⟨1 / 3 ^ k, ⟨k, 1, by simp⟩⟩
    have hw : (3 ^ k : ℕ) • w = one := by
      apply Subtype.ext
      simp [w, one]
    have h1 : s one = (3 ^ k : ℕ) • s w := by rw [← hw, map_nsmul]
    obtain ⟨⟨u', hu'⟩, -⟩ := (s w).2
    have h0 : (s one).1 0 = (3 ^ k : ℕ) * (s w).1 0 := by
      rw [h1]; simp
    rw [hu, hu'] at h0
    refine ⟨u', ?_⟩
    have h0' : (u : ℚ) = (((3 : ℤ) ^ k * u' : ℤ) : ℚ) := by
      rw [h0]; push_cast; ring
    exact_mod_cast h0'
  have hu0 : u = 0 := by
    by_contra hne
    have h1 := Int.natAbs_dvd_natAbs.mpr (key u.natAbs)
    rw [Int.natAbs_pow] at h1
    have h2 : (3 : ℤ).natAbs = 3 := rfl
    rw [h2] at h1
    have h3 := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) h1
    have h4 : u.natAbs < 3 ^ u.natAbs := Nat.lt_pow_self (by norm_num)
    omega
  have hg : ((g (s one) : T) : ℚ) = 1 := by
    have h5 : g (s one) = one := by
      have := congrArg (fun φ : T →+ T => φ one) hs
      simpa using this
    exact congrArg Subtype.val h5
  rw [g_val, hu, hu0] at hg
  have hv : (s one).1 1 = -1 / 2 := by push_cast at hg; linarith
  rw [hv] at hm0
  have hq : ((3 : ℤ) ^ k0 : ℚ) = ((-2 * m0 : ℤ) : ℚ) := by
    push_cast; linarith
  have hz : (3 : ℤ) ^ k0 = -2 * m0 := by exact_mod_cast hq
  have hodd := odd3 k0
  rw [hz] at hodd
  exact (Int.not_odd_iff_even.mpr ⟨-m0, by ring⟩) hodd

end OMA.MO481541

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_481541.main) := by
  intro h
  obtain ⟨s, hs⟩ := h 2 OMA.MO481541.B ℤ OMA.MO481541.T OMA.MO481541.f OMA.MO481541.g
    OMA.MO481541.f_inj OMA.MO481541.g_surj OMA.MO481541.range_eq
    ⟨(AddEquiv.ofBijective OMA.MO481541.e OMA.MO481541.e_bij).symm⟩
  exact OMA.MO481541.no_section s hs
