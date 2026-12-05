import OMAStatements.S_arxiv_1809_07191
import Mathlib

namespace OMA.S_arxiv_1809_07191

/-- The subring of rationals whose multiplication preserves `G`. -/
def mulSubring (G : AddSubgroup ℚ) : Subring ℚ where
  carrier := {r | ∀ x ∈ G, r * x ∈ G}
  mul_mem' := by
    intro a b ha hb x hx
    rw [mul_assoc]
    exact ha _ (hb _ hx)
  one_mem' := by
    intro x hx
    simpa using hx
  add_mem' := by
    intro a b ha hb x hx
    rw [add_mul]
    exact G.add_mem (ha x hx) (hb x hx)
  zero_mem' := by
    intro x hx
    simp [G.zero_mem]
  neg_mem' := by
    intro a ha x hx
    rw [neg_mul]
    exact G.neg_mem (ha x hx)

lemma closure_le_mulSubring (G : AddSubgroup ℚ) :
    Subring.closure (invertedPrimes G) ≤ mulSubring G := by
  rw [Subring.closure_le]
  rintro r ⟨p, hp, rfl, h⟩ x hx
  have h' := h x hx 1
  simpa [div_eq_inv_mul] using h'

lemma inv_prime_mem (G : AddSubgroup ℚ) (r : ℚ) (hr : r ∈ mulSubring G) (p : ℕ)
    (hp : p.Prime) (hpd : p ∣ r.den) : ((p : ℚ)⁻¹) ∈ mulSubring G := by
  obtain ⟨m, hm⟩ := hpd
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hcop : IsCoprime r.num (p : ℤ) :=
    IsCoprime.of_isCoprime_of_dvd_right r.isCoprime_num_den
      (Int.natCast_dvd_natCast.mpr ⟨m, hm⟩)
  obtain ⟨u, v, huv⟩ := hcop
  have huv' : (u : ℚ) * r.num + v * p = 1 := by exact_mod_cast huv
  have hden : (r.den : ℚ) = p * m := by exact_mod_cast hm
  have hrm : r * m * p = r.num := by
    calc r * m * p = r * (p * m) := by ring
      _ = r * r.den := by rw [hden]
      _ = r.num := Rat.mul_den_eq_num r
  have hone : (u * (r * m) + v) * (p : ℚ) = 1 := by
    calc (u * (r * m) + v) * (p : ℚ) = u * (r * m * p) + v * p := by ring
      _ = u * r.num + v * p := by rw [hrm]
      _ = 1 := huv'
  have hinv : (p : ℚ)⁻¹ = u * (r * m) + v := (eq_inv_of_mul_eq_one_left hone).symm
  rw [hinv]
  exact add_mem (mul_mem (intCast_mem _ u) (mul_mem hr (natCast_mem _ m))) (intCast_mem _ v)

lemma mulSubring_le_closure (G : AddSubgroup ℚ) :
    mulSubring G ≤ Subring.closure (invertedPrimes G) := by
  intro r hr
  have key : ∀ n : ℕ, n ∣ r.den → ((n : ℚ)⁻¹) ∈ Subring.closure (invertedPrimes G) := by
    intro n
    induction n using Nat.recOnMul with
    | zero => intro _; simp
    | one => intro _; simp
    | prime p hp =>
      intro hpd
      apply Subring.subset_closure
      refine ⟨p, hp, rfl, ?_⟩
      intro x hx n
      have h1 : ((p : ℚ)⁻¹) ^ n ∈ mulSubring G := pow_mem (inv_prime_mem G r hr p hp hpd) n
      have h2 := h1 x hx
      rw [div_eq_inv_mul, ← inv_pow]
      exact h2
    | mul a b iha ihb =>
      intro hab
      have ha := iha (Dvd.dvd.trans (Dvd.intro _ rfl) hab)
      have hb := ihb (Dvd.dvd.trans (Dvd.intro_left _ rfl) hab)
      have : ((a * b : ℕ) : ℚ)⁻¹ = (a : ℚ)⁻¹ * (b : ℚ)⁻¹ := by
        push_cast
        rw [mul_inv]
      rw [this]
      exact mul_mem ha hb
  have hr' : r = r.num * (r.den : ℚ)⁻¹ := by
    rw [← div_eq_mul_inv, Rat.num_div_den]
  rw [hr']
  exact mul_mem (intCast_mem _ _) (key _ dvd_rfl)

/-- Multiplication by an element of the multiplier subring, as an endomorphism of `G`. -/
def mulEnd (G : AddSubgroup ℚ) : mulSubring G →+* AddMonoid.End G where
  toFun r :=
    { toFun := fun x => ⟨(r : ℚ) * x, r.2 x x.2⟩
      map_zero' := by apply Subtype.ext; simp
      map_add' := by intro x y; apply Subtype.ext; simp [mul_add] }
  map_one' := by
    apply AddMonoidHom.ext; intro x; apply Subtype.ext
    show (1 : ℚ) * (x : ℚ) = (x : ℚ)
    exact one_mul _
  map_mul' := by
    intro r s; apply AddMonoidHom.ext; intro x; apply Subtype.ext
    show ((r : ℚ) * (s : ℚ)) * (x : ℚ) = (r : ℚ) * ((s : ℚ) * (x : ℚ))
    exact mul_assoc _ _ _
  map_zero' := by
    apply AddMonoidHom.ext; intro x; apply Subtype.ext
    show (0 : ℚ) * (x : ℚ) = 0
    exact zero_mul _
  map_add' := by
    intro r s; apply AddMonoidHom.ext; intro x; apply Subtype.ext
    show ((r : ℚ) + (s : ℚ)) * (x : ℚ) = (r : ℚ) * (x : ℚ) + (s : ℚ) * (x : ℚ)
    exact add_mul _ _ _

lemma end_eq_mul (G : AddSubgroup ℚ) (h1 : (1 : ℚ) ∈ G) (f : AddMonoid.End G) (x : G) :
    ((f x : G) : ℚ) = ((f ⟨1, h1⟩ : G) : ℚ) * (x : ℚ) := by
  have h : ((x : ℚ).den : ℤ) • x = (x : ℚ).num • (⟨1, h1⟩ : G) := by
    apply Subtype.ext
    simp
  have h2 : f ((((x : ℚ).den : ℤ)) • x) = f ((x : ℚ).num • (⟨1, h1⟩ : G)) := by rw [h]
  rw [map_zsmul, map_zsmul] at h2
  have h3 := congrArg (fun y : G => (y : ℚ)) h2
  simp only [AddSubgroup.coe_zsmul, zsmul_eq_mul] at h3
  have hd : ((x : ℚ).den : ℚ) ≠ 0 := by exact_mod_cast (x : ℚ).den_nz
  have hx : ((x : ℚ).den : ℚ) * (x : ℚ) = (x : ℚ).num := Rat.den_mul_eq_num _
  apply mul_left_cancel₀ hd
  push_cast at h3
  rw [h3, ← hx]
  ring

end OMA.S_arxiv_1809_07191

open OMA.S_arxiv_1809_07191 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1809_07191.main := by
  intro G h1
  have heq : Subring.closure (invertedPrimes G) = mulSubring G :=
    le_antisymm (closure_le_mulSubring G) (mulSubring_le_closure G)
  refine ⟨(RingEquiv.subringCongr heq).trans (RingEquiv.ofBijective (mulEnd G) ⟨?_, ?_⟩)⟩
  · intro r s hrs
    have h : (r : ℚ) * 1 = (s : ℚ) * 1 :=
      congrArg (fun f : AddMonoid.End G => ((f ⟨1, h1⟩ : G) : ℚ)) hrs
    apply Subtype.ext
    rw [mul_one, mul_one] at h
    exact h
  · intro f
    refine ⟨⟨((f ⟨1, h1⟩ : G) : ℚ), ?_⟩, ?_⟩
    · intro x hx
      have h := end_eq_mul G h1 f ⟨x, hx⟩
      simp only at h
      rw [← h]
      exact (f ⟨x, hx⟩).2
    · apply AddMonoidHom.ext
      intro x
      apply Subtype.ext
      exact (end_eq_mul G h1 f x).symm
