import OMAReductions.R_SerreUniformity_serre_uniformity_R1_H2_R1
-- Credit: @Oceanswave

/-!
# Proof of `SerreUniformity.serre_uniformity.R1.H2.R1.H1`

We prove the prime-order isogeny-character extraction theorem: given a group `G` acting by
additive endomorphisms `φ : G → (A →+ A)` on an `AddCommGroup A` and preserving a subgroup `L ≤ A`
of prime order `p`, we pick a generator `x₀ ∈ L` of additive order `p` (via Cauchy's theorem
`exists_prime_addOrderOf_dvd_card`), show `a ↦ a.val • x₀` is a bijection `ZMod p → L`, extract the
eigenvalue function `α : G → ZMod p` satisfying `φ g x₀ = (α g).val • x₀`, verify `α 1 = 1` and
`α (g * h) = α g * α h`, and assemble the character `χ : G →* (ZMod p)ˣ`.
-/

theorem OMA.solution : OMA.R_SerreUniformity_serre_uniformity_R1_H2_R1.H1 := by
  intro G _ A _ φ h1 hmul p hp L hcard hinv
  have : Fact p.Prime := ⟨hp⟩
  have : Fact (1 < p) := ⟨hp.one_lt⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite L := Nat.finite_of_card_ne_zero (by rw [hcard]; exact hp.ne_zero)
  let _ : Fintype L := Fintype.ofFinite L
  have hFcard : Fintype.card L = p := by
    rw [← Nat.card_eq_fintype_card, hcard]
  obtain ⟨x₀, hord⟩ := exists_prime_addOrderOf_dvd_card (G := L) p (by rw [hFcard])
  have hmod_x0 : ∀ n : ℕ, (n % p) • x₀ = n • x₀ := fun n => by
    rw [← hord]
    exact mod_addOrderOf_nsmul x₀ n
  let c : ZMod p → L := fun a => a.val • x₀
  have hc_add : ∀ a b : ZMod p, c (a + b) = c a + c b := fun a b => by
    change (a + b).val • x₀ = a.val • x₀ + b.val • x₀
    rw [ZMod.val_add, hmod_x0, add_nsmul]
  have hc_inj : Function.Injective c := by
    intro a b hab
    have h0 : c (a - b) = 0 := by
      apply add_right_cancel (b := c b)
      rw [← hc_add, sub_add_cancel, zero_add, hab]
    have hdvd : p ∣ (a - b).val := by
      have hdvd0 : addOrderOf x₀ ∣ (a - b).val := addOrderOf_dvd_iff_nsmul_eq_zero.mpr h0
      rwa [hord] at hdvd0
    have hval0 : (a - b).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (ZMod.val_lt (a - b))
    exact sub_eq_zero.mp ((ZMod.val_eq_zero (a - b)).mp hval0)
  have hc_bij : Function.Bijective c :=
    (Fintype.bijective_iff_injective_and_card c).mpr ⟨hc_inj, by rw [ZMod.card p, hFcard]⟩
  have hmem : ∀ g : G, ∀ x : L, φ g x.1 ∈ L := fun g x => hinv g ⟨x.1, x.2, rfl⟩
  choose α hα using fun g : G => hc_bij.2 ⟨φ g x₀.1, hmem g x₀⟩
  have hα_val : ∀ g : G, φ g x₀.1 = (α g).val • x₀.1 := fun g =>
    (congrArg Subtype.val (hα g)).symm
  have hact : ∀ g : G, ∀ x : L, φ g x.1 = (α g).val • x.1 := by
    intro g x
    obtain ⟨b, hb⟩ := hc_bij.2 x
    have hx : x.1 = b.val • x₀.1 := (congrArg Subtype.val hb).symm
    rw [hx, map_nsmul, hα_val g, nsmul_left_comm]
  have hα_one : α 1 = 1 := by
    apply hc_inj
    apply Subtype.ext
    change (α 1).val • x₀.1 = (1 : ZMod p).val • x₀.1
    rw [← hα_val 1, h1, ZMod.val_one p, one_nsmul]
  have hα_mul : ∀ g h : G, α (g * h) = α g * α h := by
    intro g h
    apply hc_inj
    apply Subtype.ext
    have hmod_val : ∀ n : ℕ, (n % p) • x₀.1 = n • x₀.1 := fun n =>
      congrArg Subtype.val (hmod_x0 n)
    change (α (g * h)).val • x₀.1 = (α g * α h).val • x₀.1
    rw [← hα_val (g * h), hmul, hα_val h, map_nsmul, hα_val g, ← mul_nsmul,
      ZMod.val_mul, hmod_val]
  refine ⟨{
    toFun := fun g =>
      ⟨α g, α g⁻¹,
        by rw [← hα_mul, mul_inv_cancel, hα_one],
        by rw [← hα_mul, inv_mul_cancel, hα_one]⟩
    map_one' := Units.ext hα_one
    map_mul' := fun g h => Units.ext (hα_mul g h)
  }, fun g x hx => hact g ⟨x, hx⟩⟩
