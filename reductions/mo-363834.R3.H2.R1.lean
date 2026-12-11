import OMAReductions.R_mo_363834_R3
import Mathlib.GroupTheory.FiniteAbelian.Basic

-- Reduction mo-363834.R3.H2.R1 of step mo-363834.R3.H2
-- Credit: @para1lel

/-!
# Reduction of the odd-cardinality case of Sun's circular adjacent-sums conjecture

We reduce `OMA.R_mo_363834_R3.H2` by proving unconditionally:

1. **General modular Freiman model theorem (`odd_modular_model`)**: every odd-cardinality subset
   `A` (`3 ≤ |A|`) admitting an injective map `φ : A → Fin M` preserving equal pair sums modulo `M`
   has a circular permutation with pairwise distinct adjacent sums, via the step-`r` cyclic ordering
   (`n = 2r + 1`) on elements sorted by `φ`. The `2r + 1` adjacent sums form a strictly increasing
   integer staircase of total span `a_{2r} - a_0 < M`, hence are pairwise distinct modulo `M`.
   This strictly generalizes the interval model of `R3` for odd cardinalities and immediately closes
   every finite cyclic group (including all prime-order groups `ZMod p`), every cyclic subgroup coset,
   and every subset admitting a cyclic-quotient homomorphism injective on `A`.

2. **Full odd-order abelian groups (`full_group_rainbow`)**: every finite abelian group `G` of odd
   order at least `3` has a circular permutation with pairwise distinct adjacent sums (following the
   product-lifting construction of Akbari, Etesami, Mahini and Mahmoody, 2007, Theorem 8, combined
   with the finite abelian group structure theorem). This closes `A = G` and every subgroup coset.

3. **Affine generation reduction (`main`)**: translating by an element of `A` and passing to the
   generated subgroup reduces to subsets `A ⊆ G` that affinely generate `G` (contained in no proper
   subgroup coset), with `A.card < Fintype.card G`, `¬ IsAddCyclic G`, and no injective modular
   Freiman 2-homomorphism to any `Fin M`.

The remaining open core is split into `H1` (non-cyclic `p`-groups) and `H2` (non-cyclic groups whose
order is not a prime power). Both hypotheses are proved necessary as well as sufficient.
-/

namespace OMA.R_mo_363834_R3_H2_R1

open Classical

/-- For odd `n = 2 * r + 1 ≥ 3` and strictly increasing `a : Fin n → ℕ` with
`a ⟨2*r, _⟩ - a ⟨0, _⟩ < M`, the step-`r` cyclic ordering has pairwise distinct adjacent sums
modulo `M`. -/
private theorem odd_step_r_mod {r M : ℕ} (hr : 1 ≤ r) (a : Fin (2 * r + 1) → ℕ)
    (hmono : StrictMono a) (hspan : a ⟨2 * r, by omega⟩ - a ⟨0, by omega⟩ < M) :
    ∃ p : Equiv.Perm (Fin (2 * r + 1)),
      Function.Injective (fun j => (a (p j) + a (p (finRotate (2 * r + 1) j))) % M) := by
  have hcop : Nat.Coprime r (2 * r + 1) := by
    have h1 : Nat.gcd r (2 * r + 1) = Nat.gcd r 1 := by
      have : 2 * r + 1 = 1 + 2 * r := by omega
      rw [this, Nat.gcd_add_mul_right_right]
    simp [Nat.Coprime, h1]
  let n := 2 * r + 1
  let f : Fin n → Fin n := fun j => ⟨(j.val * r) % n, Nat.mod_lt _ (by omega)⟩
  have hf_inj : Function.Injective f := by
    intro j k hjk
    have hv : (j.val * r) % n = (k.val * r) % n := congrArg Fin.val hjk
    have hmod : j.val * r ≡ k.val * r [MOD n] := hv
    have hmod' : j.val ≡ k.val [MOD n] := Nat.ModEq.cancel_right_of_coprime hcop.symm hmod
    exact Fin.ext (Nat.ModEq.eq_of_lt_of_lt hmod' j.isLt k.isLt)
  let p : Equiv.Perm (Fin n) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
  refine ⟨p, ?_⟩
  have hrot : ∀ j : Fin n, (p (finRotate n j)).val = ((p j).val + r) % n := by
    intro j
    change (((finRotate n j).val * r) % n) = (((j.val * r) % n + r) % n)
    have hj : (finRotate n j).val = if j.val + 1 < n then j.val + 1 else 0 := by
      simpa [n] using CircularSums.rotate_value j
    rw [hj]
    split_ifs with hlt
    · rw [add_mul, one_mul, Nat.mod_add_mod]
    · have hjeq : j.val + 1 = n := by omega
      have h1 : (j.val * r + r) = n * r := by
        calc j.val * r + r = (j.val + 1) * r := by ring
          _ = n * r := by rw [hjeq]
      rw [Nat.mod_add_mod, h1, Nat.mul_mod_right, zero_mul, Nat.zero_mod]
  let idx : Fin n → Fin n := fun j =>
    ⟨if (p j).val ≤ r then 2 * (p j).val else 2 * ((p j).val - r - 1) + 1, by
      have hlt := (p j).isLt
      split_ifs <;> omega⟩
  have hidx_inj : Function.Injective idx := by
    intro j k hjk
    have hv := congrArg Fin.val hjk
    dsimp [idx] at hv
    apply p.injective
    apply Fin.ext
    split_ifs at hv <;> omega
  let s : Fin n → ℕ := fun k =>
    a ⟨k.val / 2, by omega⟩ + a ⟨(k.val + 1) / 2 + r, by omega⟩
  have hs_mono : StrictMono s := by
    intro k₁ k₂ hlt
    dsimp [s]
    have h1 : k₁.val / 2 ≤ k₂.val / 2 := Nat.div_le_div_right (le_of_lt hlt)
    have h2 : (k₁.val + 1) / 2 + r ≤ (k₂.val + 1) / 2 + r := by
      have := Nat.div_le_div_right (c := 2) (show k₁.val + 1 ≤ k₂.val + 1 by omega)
      omega
    have hstrict : k₁.val / 2 < k₂.val / 2 ∨ (k₁.val + 1) / 2 + r < (k₂.val + 1) / 2 + r := by
      omega
    rcases hstrict with h | h
    · exact add_lt_add_of_lt_of_le (hmono h) (hmono.monotone h2)
    · exact add_lt_add_of_le_of_lt (hmono.monotone h1) (hmono h)
  have hedge : ∀ j : Fin n, a (p j) + a (p (finRotate n j)) = s (idx j) := by
    intro j
    have hlt := (p j).isLt
    have hrj := hrot j
    dsimp only [s, idx]
    split_ifs with hle
    · have h1 : (p j).val + r < n := by omega
      have h2 : (p (finRotate n j)).val = (p j).val + r := by
        rw [hrj, Nat.mod_eq_of_lt h1]
      congr 1
      · apply congrArg a; apply Fin.ext; dsimp; omega
      · apply congrArg a; apply Fin.ext; dsimp; rw [h2]; omega
    · have h2 : (p (finRotate n j)).val = (p j).val - r - 1 := by
        rw [hrj]
        have hsub : (p j).val + r = n + ((p j).val - r - 1) := by omega
        rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
      rw [add_comm]
      congr 1
      · apply congrArg a; apply Fin.ext; dsimp; rw [h2]; omega
      · apply congrArg a; apply Fin.ext; dsimp; omega
  have hdiff : ∀ k₁ k₂ : Fin n, k₁ < k₂ → s k₂ - s k₁ < M := by
    intro k₁ k₂ hlt
    have hlo : s ⟨0, by omega⟩ ≤ s k₁ := hs_mono.monotone (Nat.zero_le _)
    have hhi : s k₂ ≤ s ⟨2 * r, by omega⟩ := hs_mono.monotone (show k₂.val ≤ 2 * r by omega)
    have hs0 : s ⟨0, by omega⟩ = a ⟨0, by omega⟩ + a ⟨r, by omega⟩ := by
      dsimp only [s]
      congr 1
      apply congrArg a; apply Fin.ext; dsimp; omega
    have hsn : s ⟨2 * r, by omega⟩ = a ⟨r, by omega⟩ + a ⟨2 * r, by omega⟩ := by
      dsimp only [s]
      congr 1 <;> (apply congrArg a; apply Fin.ext; dsimp; omega)
    have ha0 : a ⟨0, by omega⟩ ≤ a ⟨2 * r, by omega⟩ := hmono.monotone (by simp)
    omega
  intro j k hjk
  dsimp only at hjk
  change (a (p j) + a (p (finRotate n j))) % M = (a (p k) + a (p (finRotate n k))) % M at hjk
  rw [hedge j, hedge k] at hjk
  apply hidx_inj
  rcases lt_trichotomy (idx j) (idx k) with hlt | heq | hgt
  · exfalso
    have hlt_s : s (idx j) < s (idx k) := hs_mono hlt
    have hd : s (idx k) - s (idx j) < M := hdiff _ _ hlt
    have hmod : s (idx j) ≡ s (idx k) [MOD M] := hjk
    have hdvd : M ∣ s (idx k) - s (idx j) := (Nat.modEq_iff_dvd' (le_of_lt hlt_s)).mp hmod
    have hpos : 0 < s (idx k) - s (idx j) := by omega
    have hle : M ≤ s (idx k) - s (idx j) := Nat.le_of_dvd hpos hdvd
    omega
  · exact heq
  · exfalso
    have hlt_s : s (idx k) < s (idx j) := hs_mono hgt
    have hd : s (idx j) - s (idx k) < M := hdiff _ _ hgt
    have hmod : s (idx k) ≡ s (idx j) [MOD M] := hjk.symm
    have hdvd : M ∣ s (idx j) - s (idx k) := (Nat.modEq_iff_dvd' (le_of_lt hlt_s)).mp hmod
    have hpos : 0 < s (idx j) - s (idx k) := by omega
    have hle : M ≤ s (idx j) - s (idx k) := Nat.le_of_dvd hpos hdvd
    omega

/-- Any odd-cardinality subset `A` (`3 ≤ |A|`) admitting an injective modular Freiman
2-homomorphism into `Fin M` has a circular permutation with pairwise distinct adjacent sums. -/
private theorem odd_modular_model {G : Type} [AddCommGroup G] (A : Finset G)
    (hge : 3 ≤ A.card) (hodd : Odd A.card)
    (hmod : ∃ (M : ℕ) (φ : A → Fin M), Function.Injective φ ∧
      ∀ a b c d : A, (a : G) + b = (c : G) + d →
        (φ a).val + (φ b).val ≡ (φ c).val + (φ d).val [MOD M]) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  obtain ⟨M, φ, hφ_inj, hφ_sum⟩ := hmod
  obtain ⟨r, hr_eq⟩ := hodd
  have hr : 1 ≤ r := by omega
  let : LinearOrder A := LinearOrder.lift' (fun x : A => (φ x).val) (Fin.val_injective.comp hφ_inj)
  let e : Fin A.card ≃o A := Fintype.orderIsoFinOfCardEq A (Fintype.card_coe A)
  let t : Fin (2 * r + 1) ≃ Fin A.card := finCongr hr_eq.symm
  let e' : Fin (2 * r + 1) ≃ A := t.trans e.toEquiv
  let a : Fin (2 * r + 1) → ℕ := fun i => (φ (e' i)).val
  have ha_mono : StrictMono a := by
    intro i j hij
    have hij' : t i < t j := hij
    exact e.strictMono hij'
  have ha_span : a ⟨2 * r, by omega⟩ - a ⟨0, by omega⟩ < M := by
    have hlt : a ⟨2 * r, by omega⟩ < M := (φ (e' ⟨2 * r, by omega⟩)).isLt
    omega
  obtain ⟨p, hp⟩ := odd_step_r_mod hr a ha_mono ha_span
  let f : Fin A.card ≃ A := (t.symm.trans p).trans e'
  refine ⟨f, ?_⟩
  intro i j hij
  apply t.symm.injective
  apply hp
  have h1 := hφ_sum (f i) (f (finRotate _ i)) (f j) (f (finRotate _ j)) hij
  change (a (p (t.symm i)) + a (p (t.symm (finRotate _ i)))) % M =
    (a (p (t.symm j)) + a (p (t.symm (finRotate _ j)))) % M at h1
  have hrt : ∀ k : Fin A.card, t.symm (finRotate A.card k) = finRotate (2 * r + 1) (t.symm k) := by
    intro k
    simpa [t] using (CircularSums.rotate_transport (size := hr_eq) k)
  simpa only [hrt] using h1

/-- Every subset of a finite cyclic group admits an injective modular Freiman 2-homomorphism
into `Fin (Fintype.card G)`. -/
private theorem isAddCyclic_modular_model {G : Type} [AddCommGroup G] [Fintype G]
    (hcyc : IsAddCyclic G) (A : Finset G) :
    ∃ (M : ℕ) (φ : A → Fin M), Function.Injective φ ∧
      ∀ a b c d : A, (a : G) + b = (c : G) + d →
        (φ a).val + (φ b).val ≡ (φ c).val + (φ d).val [MOD M] := by
  obtain ⟨g, hg⟩ := hcyc
  let M := Fintype.card G
  have hord : addOrderOf g = M := by
    have h1 := addOrderOf_eq_card_of_forall_mem_zmultiples hg
    rwa [Nat.card_eq_fintype_card] at h1
  have hMpos : 0 < M := by
    rw [← hord]
    exact addOrderOf_pos g
  have hrep : ∀ x : G, ∃ k : Fin M, k.val • g = x := by
    intro x
    obtain ⟨z, hz⟩ := hg x
    have hMz : (0 : ℤ) < (M : ℤ) := Int.natCast_pos.mpr hMpos
    have hmod_nonneg : 0 ≤ z % (M : ℤ) := Int.emod_nonneg z (ne_of_gt hMz)
    have hmod_lt : z % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos z hMz
    let k : ℕ := (z % (M : ℤ)).toNat
    have hk_eq : (k : ℤ) = z % (M : ℤ) := Int.toNat_of_nonneg hmod_nonneg
    have hk_lt : k < M := by omega
    refine ⟨⟨k, hk_lt⟩, ?_⟩
    have hMg : (M : ℤ) • g = 0 := by
      rw [natCast_zsmul, ← hord, addOrderOf_nsmul_eq_zero]
    have hdiv : (M : ℤ) * (z / (M : ℤ)) + (k : ℤ) = z := by
      rw [hk_eq]
      exact Int.mul_ediv_add_emod z (M : ℤ)
    calc k • g = (k : ℤ) • g := (natCast_zsmul g k).symm
      _ = ((M : ℤ) * (z / (M : ℤ)) + (k : ℤ)) • g := by
            rw [add_zsmul, mul_comm (M : ℤ), mul_zsmul, hMg, smul_zero, zero_add]
      _ = z • g := by rw [hdiv]
      _ = x := hz
  let φ : A → Fin M := fun a => Classical.choose (hrep (a : G))
  have hφ_spec : ∀ a : A, (φ a).val • g = (a : G) := fun a => Classical.choose_spec (hrep (a : G))
  refine ⟨M, φ, ?_, ?_⟩
  · intro a b hab
    apply Subtype.ext
    rw [← hφ_spec a, ← hφ_spec b, hab]
  · intro a b c d habcd
    have hmod : (φ a).val + (φ b).val ≡ (φ c).val + (φ d).val [MOD addOrderOf g] := by
      apply nsmul_eq_nsmul_iff_modEq.mp
      rw [add_nsmul, add_nsmul, hφ_spec a, hφ_spec b, hφ_spec c, hφ_spec d]
      exact habcd
    rwa [hord] at hmod

/-- Transfer a rainbow Hamiltonian cycle across an additive group isomorphism. -/
private theorem rainbow_transfer_equiv {H G : Type} [AddCommGroup H] [Fintype H]
    [AddCommGroup G] [Fintype G] (e : H ≃+ G)
    (hH : ∃ f : Fin (Fintype.card H) ≃ H, Function.Injective (fun i => f i + f (finRotate _ i))) :
    ∃ f : Fin (Fintype.card G) ≃ G, Function.Injective (fun i => f i + f (finRotate _ i)) := by
  obtain ⟨f, hf⟩ := hH
  have hcard : Fintype.card G = Fintype.card H := Fintype.card_congr e.toEquiv.symm
  let t : Fin (Fintype.card G) ≃ Fin (Fintype.card H) := finCongr hcard
  refine ⟨(t.trans f).trans e.toEquiv, ?_⟩
  intro i j hij
  apply t.injective
  apply hf
  have hij' : e (f (t i) + f (t (finRotate _ i))) = e (f (t j) + f (t (finRotate _ j))) := by
    change e (f (t i)) + e (f (t (finRotate _ i))) = e (f (t j)) + e (f (t (finRotate _ j))) at hij
    simpa only [map_add] using hij
  have h1 := e.injective hij'
  have hrt : ∀ k : Fin (Fintype.card G), t (finRotate _ k) = finRotate _ (t k) := fun k =>
    CircularSums.rotate_transport (size := hcard) k
  simpa only [hrt] using h1

/-- Base case: `ZMod m` for odd `m ≥ 3` has a rainbow Hamiltonian cycle. -/
private theorem rainbow_zmod_odd {m : ℕ} [NeZero m] (hodd : Odd m) :
    ∃ f : Fin (Fintype.card (ZMod m)) ≃ ZMod m,
      Function.Injective (fun i => f i + f (finRotate _ i)) := by
  have hcard : Fintype.card (ZMod m) = m := ZMod.card m
  let t : Fin (Fintype.card (ZMod m)) ≃ Fin m := finCongr hcard
  let e : Fin m ≃ ZMod m :=
    { toFun := fun k => (k.val : ZMod m)
      invFun := fun x => ⟨x.val, ZMod.val_lt x⟩
      left_inv := fun k => Fin.ext (ZMod.val_natCast_of_lt k.isLt)
      right_inv := fun x => ZMod.natCast_zmod_val x }
  refine ⟨t.trans e, ?_⟩
  intro i j hij
  apply t.injective
  apply CircularSums.odd_interval hodd hodd le_rfl
  have hrt : ∀ k : Fin (Fintype.card (ZMod m)), t (finRotate _ k) = finRotate m (t k) := fun k =>
    CircularSums.rotate_transport (size := hcard) k
  change ((t i).val : ZMod m) + ((t (finRotate _ i)).val : ZMod m) =
    ((t j).val : ZMod m) + ((t (finRotate _ j)).val : ZMod m) at hij
  rw [hrt i, hrt j] at hij
  have hcast : (((t i).val + (finRotate m (t i)).val : ℕ) : ZMod m) =
      (((t j).val + (finRotate m (t j)).val : ℕ) : ZMod m) := by
    simpa only [Nat.cast_add] using hij
  exact (ZMod.natCast_eq_natCast_iff _ _ m).mp hcast

/-- Product lifting (Akbari-Etesami-Mahini-Mahmoody 2007, Theorem 7/8): if `H` has a rainbow
Hamiltonian cycle (`3 ≤ |H|`) and `m` is odd, then `ZMod m × H` has a rainbow Hamiltonian cycle. -/
private theorem rainbow_prod_zmod {m : ℕ} [NeZero m] {H : Type} [AddCommGroup H] [Fintype H]
    (hm_odd : Odd m) (hH_card : 3 ≤ Fintype.card H)
    (hH : ∃ g : Fin (Fintype.card H) ≃ H, Function.Injective (fun i => g i + g (finRotate _ i))) :
    ∃ f : Fin (Fintype.card (ZMod m × H)) ≃ ZMod m × H,
      Function.Injective (fun i => f i + f (finRotate _ i)) := by
  have hm_pos : 0 < m := by obtain ⟨k, hk⟩ := hm_odd; omega
  obtain ⟨g, hg⟩ := hH
  let h := Fintype.card H
  have hh_pos : 0 < h := by omega
  have hcard : Fintype.card (ZMod m × H) = m * h := by
    rw [Fintype.card_prod, ZMod.card]
  let t : Fin (Fintype.card (ZMod m × H)) ≃ Fin (m * h) := finCongr hcard
  let toPair : Fin (m * h) → ZMod m × H := fun idx =>
    (((idx.val / h : ℕ) : ZMod m), g ⟨idx.val % h, Nat.mod_lt _ hh_pos⟩)
  have htoPair_inj : Function.Injective toPair := by
    intro a b hab
    have h1 : (((a.val / h : ℕ) : ZMod m)) = (((b.val / h : ℕ) : ZMod m)) := congrArg Prod.fst hab
    have h2 : g ⟨a.val % h, Nat.mod_lt _ hh_pos⟩ = g ⟨b.val % h, Nat.mod_lt _ hh_pos⟩ :=
      congrArg Prod.snd hab
    have hmod_eq : a.val % h = b.val % h := congrArg Fin.val (g.injective h2)
    have ha_div : a.val / h < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq a.isLt (mul_comm m h))
    have hb_div : b.val / h < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq b.isLt (mul_comm m h))
    have hdiv_eq : a.val / h = b.val / h := by
      have hm_eq := (ZMod.natCast_eq_natCast_iff _ _ m).mp h1
      exact Nat.ModEq.eq_of_lt_of_lt hm_eq ha_div hb_div
    apply Fin.ext
    rw [← Nat.div_add_mod a.val h, ← Nat.div_add_mod b.val h, hdiv_eq, hmod_eq]
  let e : Fin (m * h) ≃ ZMod m × H :=
    Equiv.ofBijective toPair
      ((Fintype.bijective_iff_injective_and_card toPair).mpr ⟨htoPair_inj, by rw [Fintype.card_fin, hcard]⟩)
  have htwo_cancel : ∀ x y : ZMod m, (2 : ZMod m) * x = (2 : ZMod m) * y → x = y := by
    intro x y hxy
    have hcop : Nat.Coprime 2 m := Nat.coprime_two_left.mpr hm_odd
    have hu : IsUnit (2 : ZMod m) := (ZMod.isUnit_iff_coprime 2 m).mpr hcop
    exact hu.mul_left_cancel hxy
  have hstep : ∀ idx : Fin (m * h),
      let k := idx.val / h
      let i : Fin h := ⟨idx.val % h, Nat.mod_lt _ hh_pos⟩
      (toPair idx + toPair (finRotate (m * h) idx)).2 = g i + g (finRotate h i) ∧
      (toPair idx + toPair (finRotate (m * h) idx)).1 =
        if i.val + 1 < h then (2 : ZMod m) * (k : ZMod m)
        else (2 : ZMod m) * (k : ZMod m) + 1 := by
    intro idx
    dsimp only
    let k := idx.val / h
    let i : Fin h := ⟨idx.val % h, Nat.mod_lt _ hh_pos⟩
    have hk_lt : k < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq idx.isLt (mul_comm m h))
    have hidx_eq : idx.val = k * h + i.val := by
      have := Nat.div_add_mod idx.val h
      dsimp only [k, i]
      linarith
    have hrot_mh := CircularSums.rotate_value idx
    have hrot_h := CircularSums.rotate_value i
    by_cases hi : i.val + 1 < h
    · have hlt_mh : idx.val + 1 < m * h := by
        have : k + 1 ≤ m := by omega
        nlinarith
      have hrv : (finRotate (m * h) idx).val = k * h + (i.val + 1) := by
        rw [hrot_mh, if_pos hlt_mh]; omega
      have hdiv : (finRotate (m * h) idx).val / h = k := by
        rw [hrv, mul_comm k h, Nat.mul_add_div hh_pos, Nat.div_eq_of_lt hi, add_zero]
      have hmod : (finRotate (m * h) idx).val % h = i.val + 1 := by
        rw [hrv, mul_comm k h, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
      constructor
      · dsimp only [toPair, Prod.snd_add]
        congr 2
        apply Fin.ext
        dsimp only
        rw [hrot_h, if_pos hi, hmod]
      · dsimp only [toPair, Prod.fst_add]
        rw [if_pos hi, hdiv]
        ring
    · have hi_eq : i.val + 1 = h := by omega
      by_cases hk : k + 1 < m
      · have hlt_mh : idx.val + 1 < m * h := by nlinarith
        have hrv : (finRotate (m * h) idx).val = (k + 1) * h := by
          rw [hrot_mh, if_pos hlt_mh]; nlinarith
        have hdiv : (finRotate (m * h) idx).val / h = k + 1 := by
          rw [hrv, Nat.mul_div_cancel _ hh_pos]
        have hmod : (finRotate (m * h) idx).val % h = 0 := by
          rw [hrv, Nat.mul_mod_left]
        constructor
        · dsimp only [toPair, Prod.snd_add]
          congr 2
          apply Fin.ext
          dsimp only
          rw [hrot_h, if_neg hi, hmod]
        · dsimp only [toPair, Prod.fst_add]
          rw [if_neg hi, hdiv, Nat.cast_add, Nat.cast_one]
          ring
      · have hk_eq : k + 1 = m := by omega
        have hnotlt : ¬ (idx.val + 1 < m * h) := by nlinarith
        have hrv : (finRotate (m * h) idx).val = 0 := by
          rw [hrot_mh, if_neg hnotlt]
        have hdiv : (finRotate (m * h) idx).val / h = 0 := by rw [hrv]; simp
        have hmod : (finRotate (m * h) idx).val % h = 0 := by rw [hrv]; simp
        constructor
        · dsimp only [toPair, Prod.snd_add]
          congr 2
          apply Fin.ext
          dsimp only
          rw [hrot_h, if_neg hi, hmod]
        · dsimp only [toPair, Prod.fst_add]
          rw [if_neg hi, hdiv, Nat.cast_zero, add_zero]
          have hkm : ((k : ZMod m) + 1) = 0 := by
            rw [← Nat.cast_one, ← Nat.cast_add, hk_eq, ZMod.natCast_self]
          calc (k : ZMod m) = (k : ZMod m) + ((k : ZMod m) + 1) := by rw [hkm, add_zero]
            _ = (2 : ZMod m) * (k : ZMod m) + 1 := by ring
  refine ⟨t.trans e, ?_⟩
  intro a b hab
  apply t.injective
  have hrt : ∀ x : Fin (Fintype.card (ZMod m × H)), t (finRotate _ x) = finRotate (m * h) (t x) :=
    fun x => CircularSums.rotate_transport (size := hcard) x
  change toPair (t a) + toPair (t (finRotate _ a)) = toPair (t b) + toPair (t (finRotate _ b)) at hab
  rw [hrt a, hrt b] at hab
  have ha_step := hstep (t a)
  have hb_step := hstep (t b)
  have h2 := congrArg Prod.snd hab
  rw [ha_step.1, hb_step.1] at h2
  have hi_eq : (⟨(t a).val % h, Nat.mod_lt _ hh_pos⟩ : Fin h) =
      ⟨(t b).val % h, Nat.mod_lt _ hh_pos⟩ := hg h2
  have hmod_eq : (t a).val % h = (t b).val % h := congrArg Fin.val hi_eq
  have h1 := congrArg Prod.fst hab
  rw [ha_step.2, hb_step.2] at h1
  have hdiv_zmod : ((t a).val / h : ZMod m) = ((t b).val / h : ZMod m) := by
    by_cases hlt : (t a).val % h + 1 < h
    · have hlt' : (t b).val % h + 1 < h := by omega
      rw [if_pos hlt, if_pos hlt'] at h1
      exact htwo_cancel _ _ h1
    · have hlt' : ¬ ((t b).val % h + 1 < h) := by omega
      rw [if_neg hlt, if_neg hlt'] at h1
      exact htwo_cancel _ _ (add_right_cancel h1)
  have ha_div : (t a).val / h < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (t a).isLt (mul_comm m h))
  have hb_div : (t b).val / h < m := Nat.div_lt_of_lt_mul (lt_of_lt_of_eq (t b).isLt (mul_comm m h))
  have hdiv_eq : (t a).val / h = (t b).val / h :=
    Nat.ModEq.eq_of_lt_of_lt ((ZMod.natCast_eq_natCast_iff _ _ m).mp hdiv_zmod) ha_div hb_div
  apply Fin.ext
  rw [← Nat.div_add_mod (t a).val h, ← Nat.div_add_mod (t b).val h, hdiv_eq, hmod_eq]

/-- Every finite product `∀ i : Fin n, ZMod (m i)` of odd-order cyclic groups with
total order at least `3` has a rainbow Hamiltonian cycle. -/
private theorem rainbow_pi_fin_zmod :
    ∀ (n : ℕ) (m : Fin n → ℕ) [∀ i, NeZero (m i)],
      (∀ i, Odd (m i)) → 3 ≤ ∏ i : Fin n, m i →
      ∃ f : Fin (Fintype.card (∀ i : Fin n, ZMod (m i))) ≃ (∀ i : Fin n, ZMod (m i)),
        Function.Injective (fun i => f i + f (finRotate _ i)) := by
  intro n
  induction n with
  | zero =>
    intro m _ _ hprod
    simp at hprod
  | succ n ih =>
    intro m _ hodd hprod
    let m0 := m 0
    let ms : Fin n → ℕ := fun i => m i.succ
    have : NeZero m0 := inferInstanceAs (NeZero (m 0))
    have : ∀ i : Fin n, NeZero (ms i) := fun i => inferInstanceAs (NeZero (m i.succ))
    have hm0_odd : Odd m0 := hodd 0
    have hms_odd : ∀ i : Fin n, Odd (ms i) := fun i => hodd i.succ
    have hprod_split : ∏ i : Fin (n + 1), m i = m0 * ∏ i : Fin n, ms i :=
      Fin.prod_univ_succ m
    have hpi_equiv : (∀ i : Fin (n + 1), ZMod (m i)) ≃+
        ZMod m0 × (∀ i : Fin n, ZMod (ms i)) :=
      { toFun := fun v => (v 0, fun i => v i.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => by
          funext i
          refine Fin.cases ?_ ?_ i
          · simp
          · intro j; simp
        right_inv := fun p => by
          ext
          · simp
          · simp
        map_add' := fun v w => by
          ext
          · simp
          · simp }
    have hms_card : Fintype.card (∀ i : Fin n, ZMod (ms i)) = ∏ i : Fin n, ms i := by
      rw [Fintype.card_pi]
      refine Finset.prod_congr rfl fun i _ => ZMod.card (ms i)
    have hms_odd_prod : Odd (∏ i : Fin n, ms i) := by
      refine Finset.prod_induction ms Odd (fun a b ha hb => ha.mul hb) odd_one (fun i _ => hms_odd i)
    by_cases hms1 : (∏ i : Fin n, ms i) = 1
    · have hm03 : 3 ≤ m0 := by
        rw [hprod_split, hms1, mul_one] at hprod
        exact hprod
      have hsub : Subsingleton (∀ i : Fin n, ZMod (ms i)) := by
        rw [← Fintype.card_le_one_iff_subsingleton, hms_card, hms1]
      let eZ0 : ZMod m0 ≃+ ZMod m0 × (∀ i : Fin n, ZMod (ms i)) :=
        { toFun := fun x => (x, 0)
          invFun := Prod.fst
          left_inv := fun _ => rfl
          right_inv := fun p => Prod.ext rfl (Subsingleton.elim 0 p.2)
          map_add' := fun _ _ => Prod.ext rfl (add_zero 0).symm }
      let eZ : ZMod m0 ≃+ (∀ i : Fin (n + 1), ZMod (m i)) := eZ0.trans hpi_equiv.symm
      exact rainbow_transfer_equiv eZ (rainbow_zmod_odd hm0_odd)
    · have hms3 : 3 ≤ ∏ i : Fin n, ms i := by
        obtain ⟨k, hk⟩ := hms_odd_prod
        omega
      have hIH := ih ms hms_odd hms3
      have hH3 : 3 ≤ Fintype.card (∀ i : Fin n, ZMod (ms i)) := by
        rw [hms_card]; exact hms3
      exact rainbow_transfer_equiv hpi_equiv.symm (rainbow_prod_zmod hm0_odd hH3 hIH)

/-- Akbari-Etesami-Mahini-Mahmoody (2007), Theorem 8: every finite abelian group of odd order
at least `3` admits a circular permutation with pairwise distinct adjacent sums. -/
private theorem full_group_rainbow {G : Type} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (h3 : 3 ≤ Fintype.card G) :
    ∃ f : Fin (Fintype.card G) ≃ G, Function.Injective (fun i => f i + f (finRotate _ i)) := by
  obtain ⟨ι, hιfin, p, hp, e, ⟨hiso⟩⟩ := AddCommGroup.equiv_directSum_zmod_of_finite G
  let _ : Fintype ι := hιfin
  let eι : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let m : Fin (Fintype.card ι) → ℕ := fun j => p (eι.symm j) ^ e (eι.symm j)
  have : ∀ j, NeZero (m j) := fun j => ⟨ne_of_gt (pow_pos (hp _).pos _)⟩
  have : ∀ i, NeZero (p i ^ e i) := fun i => ⟨ne_of_gt (pow_pos (hp i).pos _)⟩
  let eqv := Equiv.piCongrLeft' (fun i : ι => ZMod (p i ^ e i)) eι
  have e1 : (∀ j : Fin (Fintype.card ι), ZMod (m j)) ≃+ (∀ i : ι, ZMod (p i ^ e i)) :=
    (AddEquiv.mk eqv (fun _ _ => rfl)).symm
  have e2 : (∀ i : ι, ZMod (p i ^ e i)) ≃+ DirectSum ι (fun i => ZMod (p i ^ e i)) :=
    (DirectSum.linearEquivFunOnFintype ℤ ι (fun i => ZMod (p i ^ e i))).toAddEquiv.symm
  let hpi_iso : (∀ j : Fin (Fintype.card ι), ZMod (m j)) ≃+ G := (e1.trans e2).trans hiso.symm
  have hcard_eq : Fintype.card G = ∏ j : Fin (Fintype.card ι), m j := by
    rw [← Fintype.card_congr hpi_iso.toEquiv, Fintype.card_pi]
    exact Finset.prod_congr rfl fun j _ => ZMod.card (m j)
  have hm_odd : ∀ j : Fin (Fintype.card ι), Odd (m j) := by
    intro j
    have hdvd : m j ∣ ∏ k : Fin (Fintype.card ι), m k :=
      Finset.dvd_prod_of_mem m (Finset.mem_univ j)
    rw [← hcard_eq] at hdvd
    exact hodd.of_dvd_nat hdvd
  have hm3 : 3 ≤ ∏ j : Fin (Fintype.card ι), m j := by omega
  exact rainbow_transfer_equiv hpi_iso (rainbow_pi_fin_zmod (Fintype.card ι) m hm_odd hm3)

/-- If `A = Finset.univ` (`A.card = Fintype.card G`), `A` has a rainbow cycle. -/
private theorem full_finset_rainbow {G : Type} [AddCommGroup G] [Fintype G]
    (hodd : Odd (Fintype.card G)) (A : Finset G) (h3 : 3 ≤ A.card)
    (hfull : A.card = Fintype.card G) :
    ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G)) := by
  have hAuniv : A = Finset.univ := Finset.eq_univ_of_card A hfull
  obtain ⟨f, hf⟩ := full_group_rainbow hodd (by omega)
  let t : Fin A.card ≃ Fin (Fintype.card G) := finCongr hfull
  let e : G ≃ A :=
    { toFun := fun x => ⟨x, by rw [hAuniv]; exact Finset.mem_univ x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine ⟨(t.trans f).trans e, ?_⟩
  intro i j hij
  apply t.injective
  apply hf
  have hrt : ∀ k : Fin A.card, t (finRotate _ k) = finRotate _ (t k) := fun k =>
    CircularSums.rotate_transport (size := hfull) k
  simpa only [Equiv.trans_apply, e, Equiv.coe_fn_mk, hrt] using hij

/-- Non-cyclic odd-order `p`-group core: odd-cardinality proper subsets (`9 ≤ |A| < |G|`) that
affinely generate `G` and admit no injective modular Freiman 2-homomorphism into any `Fin M`. -/
def H1 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G],
    Odd (Fintype.card G) →
    ¬ IsAddCyclic G →
    (∃ p k : ℕ, p.Prime ∧ Fintype.card G = p ^ k) →
    ∀ A : Finset G, 9 ≤ A.card → A.card < Fintype.card G → Odd A.card →
      (∀ (K : AddSubgroup G) (b : G), (∀ x ∈ A, x - b ∈ K) → K = ⊤) →
      (¬ ∃ (M : ℕ) (φ : A → Fin M), Function.Injective φ ∧
        ∀ a b c d : A, (a : G) + b = (c : G) + d →
          (φ a).val + (φ b).val ≡ (φ c).val + (φ d).val [MOD M]) →
      ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))

/-- Non-cyclic odd-order non-`p`-group core: odd-cardinality proper subsets (`9 ≤ |A| < |G|`) that
affinely generate `G` and admit no injective modular Freiman 2-homomorphism into any `Fin M`. -/
def H2 : Prop :=
  ∀ (G : Type) [AddCommGroup G] [Fintype G],
    Odd (Fintype.card G) →
    ¬ IsAddCyclic G →
    (¬ ∃ p k : ℕ, p.Prime ∧ Fintype.card G = p ^ k) →
    ∀ A : Finset G, 9 ≤ A.card → A.card < Fintype.card G → Odd A.card →
      (∀ (K : AddSubgroup G) (b : G), (∀ x ∈ A, x - b ∈ K) → K = ⊤) →
      (¬ ∃ (M : ℕ) (φ : A → Fin M), Function.Injective φ ∧
        ∀ a b c d : A, (a : G) + b = (c : G) + d →
          (φ a).val + (φ b).val ≡ (φ c).val + (φ d).val [MOD M]) →
      ∃ f : Fin A.card ≃ A, Function.Injective (fun i => (f i : G) + (f (finRotate _ i) : G))

/-- Both hypotheses are necessary consequences of `OMA.R_mo_363834_R3.H2`. -/
theorem necessary (h : OMA.R_mo_363834_R3.H2) : H1 ∧ H2 := by
  have hno_interval : ∀ {G : Type} [AddCommGroup G] {A : Finset G},
      (¬ ∃ (M : ℕ) (φ : A → Fin M), Function.Injective φ ∧
        ∀ a b c d : A, (a : G) + b = (c : G) + d →
          (φ a).val + (φ b).val ≡ (φ c).val + (φ d).val [MOD M]) →
      ¬ ∃ (M : ℕ) (e : Fin A.card ≃ A), Odd M ∧ A.card ≤ M ∧
        ∀ i j k l : Fin A.card, (e i : G) + (e j : G) = (e k : G) + (e l : G) →
          i.val + j.val ≡ k.val + l.val [MOD M] := by
    intro G _ A hnomod ⟨M, e, _, hle, he⟩
    apply hnomod
    let φ : A → Fin M := fun a => ⟨(e.symm a).val, lt_of_lt_of_le (e.symm a).isLt hle⟩
    refine ⟨M, φ, ?_, ?_⟩
    · intro a b hab
      have hv : (φ a).val = (φ b).val := congrArg Fin.val hab
      exact e.symm.injective (Fin.ext hv)
    · intro a b c d habcd
      have h1 := he (e.symm a) (e.symm b) (e.symm c) (e.symm d)
        (by simpa only [Equiv.apply_symm_apply] using habcd)
      exact h1
  constructor
  · intro G _ _ hodd _ _ A h9 _ hAodd _ hnomod
    exact h G hodd A h9 hAodd (hno_interval hnomod)
  · intro G _ _ hodd _ _ A h9 _ hAodd _ hnomod
    exact h G hodd A h9 hAodd (hno_interval hnomod)

theorem main : H1 → H2 → OMA.R_mo_363834_R3.H2 := by
  intro h1 h2 G _ _ hodd A h9 hAodd _
  have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a₀, ha₀⟩ := hAne
  let S : Set G := (fun x => x - a₀) '' (A : Set G)
  let H : AddSubgroup G := AddSubgroup.closure S
  have hH_odd : Odd (Fintype.card H) := by
    have hdvd : Fintype.card H ∣ Fintype.card G := by
      refine ⟨H.index, ?_⟩
      have hm := AddSubgroup.index_mul_card H
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, mul_comm] at hm
      exact hm.symm
    exact hodd.of_dvd_nat hdvd
  let emb : {x // x ∈ A} ↪ H :=
    ⟨fun x => ⟨x.1 - a₀, AddSubgroup.subset_closure ⟨x.1, x.2, rfl⟩⟩, by
      intro x y hxy
      apply Subtype.ext
      exact sub_left_inj.mp (congrArg Subtype.val hxy)⟩
  let A' : Finset H := A.attach.map emb
  have hA'_card : A'.card = A.card := by
    rw [Finset.card_map, Finset.card_attach]
  have hA'_9 : 9 ≤ A'.card := by omega
  have hA'_odd : Odd A'.card := by rw [hA'_card]; exact hAodd
  have hA'_gen : ∀ (K : AddSubgroup H) (b : H), (∀ x ∈ A', x - b ∈ K) → K = ⊤ := by
    intro K b hKb
    have h0mem : (0 : H) ∈ A' := by
      rw [Finset.mem_map]
      refine ⟨⟨a₀, ha₀⟩, Finset.mem_attach _ _, ?_⟩
      apply Subtype.ext
      exact sub_self a₀
    have hnegb : -b ∈ K := by
      simpa only [zero_sub] using hKb 0 h0mem
    have hbK : b ∈ K := neg_neg b ▸ K.neg_mem hnegb
    have hA'K : ∀ x ∈ A', x ∈ K := by
      intro x hx
      have hxb := hKb x hx
      simpa only [sub_add_cancel] using K.add_mem hxb hbK
    rw [eq_top_iff]
    intro y _
    let K' : AddSubgroup G := K.map H.subtype
    have hSK' : S ⊆ (K' : Set G) := by
      rintro z ⟨x, hx, rfl⟩
      have hx' : (⟨x - a₀, AddSubgroup.subset_closure ⟨x, hx, rfl⟩⟩ : H) ∈ A' := by
        rw [Finset.mem_map]
        exact ⟨⟨x, hx⟩, Finset.mem_attach _ _, rfl⟩
      exact ⟨⟨x - a₀, AddSubgroup.subset_closure ⟨x, hx, rfl⟩⟩, hA'K _ hx', rfl⟩
    have hHK' : H ≤ K' := (AddSubgroup.closure_le K').mpr hSK'
    obtain ⟨w, hwK, hwy⟩ := hHK' y.property
    have hweq : w = y := Subtype.ext hwy
    rwa [← hweq]
  have hsolve_A' :
      ∃ f : Fin A'.card ≃ A', Function.Injective (fun i => (f i : H) + (f (finRotate _ i) : H)) := by
    by_cases hfull : A'.card = Fintype.card H
    · exact full_finset_rainbow hH_odd A' (by omega) hfull
    by_cases hcyc : IsAddCyclic H
    · exact odd_modular_model A' (by omega) hA'_odd (isAddCyclic_modular_model hcyc A')
    by_cases hmod : ∃ (M : ℕ) (φ : A' → Fin M), Function.Injective φ ∧
        ∀ a b c d : A', (a : H) + b = (c : H) + d →
          (φ a).val + (φ b).val ≡ (φ c).val + (φ d).val [MOD M]
    · exact odd_modular_model A' (by omega) hA'_odd hmod
    have hlt : A'.card < Fintype.card H :=
      lt_of_le_of_ne (Finset.card_le_univ A') hfull
    by_cases hpg : ∃ p k : ℕ, p.Prime ∧ Fintype.card H = p ^ k
    · exact h1 H hH_odd hcyc hpg A' hA'_9 hlt hA'_odd hA'_gen hmod
    · exact h2 H hH_odd hcyc hpg A' hA'_9 hlt hA'_odd hA'_gen hmod
  obtain ⟨f', hf'⟩ := hsolve_A'
  let lift : A' ≃ A :=
    { toFun := fun y =>
        ⟨(y : H).1 + a₀, by
          have hy := y.property
          rw [Finset.mem_map] at hy
          obtain ⟨⟨x, hx⟩, _, hxy⟩ := hy
          have hval : (y : H).1 = x - a₀ := (congrArg Subtype.val hxy).symm
          rw [hval, sub_add_cancel]
          exact hx⟩
      invFun := fun x =>
        ⟨⟨(x : G) - a₀, AddSubgroup.subset_closure ⟨x.1, x.2, rfl⟩⟩, by
          rw [Finset.mem_map]
          exact ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩⟩
      left_inv := fun y => by
        apply Subtype.ext
        apply Subtype.ext
        exact add_sub_cancel_right _ _
      right_inv := fun x => by
        apply Subtype.ext
        exact sub_add_cancel _ _ }
  let t : Fin A.card ≃ Fin A'.card := finCongr hA'_card.symm
  refine ⟨(t.trans f').trans lift, ?_⟩
  intro i j hij
  apply t.injective
  apply hf'
  have hrt : ∀ k : Fin A.card, t (finRotate _ k) = finRotate _ (t k) := fun k =>
    CircularSums.rotate_transport (size := hA'_card.symm) k
  change ((f' (t i) : H).1 + a₀) + ((f' (t (finRotate _ i)) : H).1 + a₀) =
    ((f' (t j) : H).1 + a₀) + ((f' (t (finRotate _ j)) : H).1 + a₀) at hij
  rw [hrt i, hrt j] at hij
  apply Subtype.ext
  change (f' (t i) : H).1 + (f' (finRotate _ (t i)) : H).1 =
    (f' (t j) : H).1 + (f' (finRotate _ (t j)) : H).1
  linear_combination (norm := abel) hij

end OMA.R_mo_363834_R3_H2_R1
