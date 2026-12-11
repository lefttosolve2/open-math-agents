import OMAStatements.S_mo_470826
import Mathlib.Tactic

open OMA.S_mo_470826

namespace OMA.P_mo_470826

lemma mem_pointStab {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {g : Equiv.Perm X} :
    g ∈ pointStab G x ↔ g ∈ G.carrier ∧ g x = x := by
  simp [pointStab]

lemma mem_twoPointStab {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x y : X} {g : Equiv.Perm X} :
    g ∈ twoPointStab G x y ↔ g ∈ G.carrier ∧ g x = x ∧ g y = y := by
  simp [twoPointStab]

lemma pointStab_one_mem {X : Type*} [Fintype X] [DecidableEq X]
    (G : FinPermGroup X) (x : X) : (1 : Equiv.Perm X) ∈ pointStab G x := by
  simp [pointStab, G.one_mem]

lemma pointStab_mul_mem {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {g h : Equiv.Perm X}
    (hg : g ∈ pointStab G x) (hh : h ∈ pointStab G x) :
    g * h ∈ pointStab G x := by
  rw [mem_pointStab] at hg hh ⊢
  exact ⟨G.mul_mem g h hg.1 hh.1, by simp [Equiv.Perm.mul_apply, hg.2, hh.2]⟩

lemma pointStab_inv_mem {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {g : Equiv.Perm X}
    (hg : g ∈ pointStab G x) : g⁻¹ ∈ pointStab G x := by
  rw [mem_pointStab] at hg ⊢
  refine ⟨G.inv_mem g hg.1, ?_⟩
  calc
    g⁻¹ x = g⁻¹ (g x) := by rw [hg.2]
    _ = x := g.left_inv x

lemma twoPointStab_subset_pointStab {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x y : X} : twoPointStab G x y ⊆ pointStab G x := by
  intro g hg
  rw [mem_twoPointStab] at hg
  rw [mem_pointStab]
  exact ⟨hg.1, hg.2.1⟩

lemma twoPointStab_mul_mem {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x y : X} {g h : Equiv.Perm X}
    (hg : g ∈ twoPointStab G x y) (hh : h ∈ twoPointStab G x y) :
    g * h ∈ twoPointStab G x y := by
  rw [mem_twoPointStab] at hg hh ⊢
  exact ⟨G.mul_mem g h hg.1 hh.1,
    by simp [Equiv.Perm.mul_apply, hg.2.1, hh.2.1],
    by simp [Equiv.Perm.mul_apply, hg.2.2, hh.2.2]⟩

lemma twoPointStab_inv_mem {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x y : X} {g : Equiv.Perm X}
    (hg : g ∈ twoPointStab G x y) : g⁻¹ ∈ twoPointStab G x y := by
  rw [mem_twoPointStab] at hg ⊢
  refine ⟨G.inv_mem g hg.1, ?_, ?_⟩
  · calc
      g⁻¹ x = g⁻¹ (g x) := by rw [hg.2.1]
      _ = x := g.left_inv x
  · calc
      g⁻¹ y = g⁻¹ (g y) := by rw [hg.2.2]
      _ = y := g.left_inv y

lemma N_subset_carrier {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hN : IsAbelianNormalInStab G x N) : N ⊆ G.carrier := by
  intro h hh
  exact (mem_pointStab.mp (hN.2.1 hh)).1

lemma N_apply_ne {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hN : IsAbelianNormalInStab G x N) {h : Equiv.Perm X} (hh : h ∈ N)
    {y : X} (hy : y ≠ x) : h y ≠ x := by
  intro hhy
  have hx : h x = x := (mem_pointStab.mp (hN.2.1 hh)).2
  apply hy
  exact h.injective (hhy.trans hx.symm)

lemma N_injOn_apply {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hN : IsAbelianNormalInStab G x N) (hsemi : ActsSemiregularlyOff N x)
    {y : X} (hy : y ≠ x) : Set.InjOn (fun h : Equiv.Perm X => h y) N := by
  intro h₁ hh₁ h₂ hh₂ heq
  have hinv : h₂⁻¹ ∈ N := hN.2.2.2.1 h₂ hh₂
  have hmul : h₂⁻¹ * h₁ ∈ N := hN.2.2.1 h₂⁻¹ hinv h₁ hh₁
  have hfix : (h₂⁻¹ * h₁) y = y := by
    dsimp only at heq
    rw [Equiv.Perm.mul_apply, heq, ← Equiv.Perm.mul_apply h₂⁻¹ h₂, inv_mul_cancel,
      Equiv.Perm.one_apply]
  have h1 : h₂⁻¹ * h₁ = 1 := hsemi (h₂⁻¹ * h₁) hmul y hy hfix
  exact (inv_mul_eq_one.mp h1).symm

def nOrbit {X : Type*} [Fintype X] [DecidableEq X]
    (N : Finset (Equiv.Perm X)) (y : X) : Finset X :=
  N.image (fun h => h y)

lemma mem_nOrbit_self {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hN : IsAbelianNormalInStab G x N) (y : X) : y ∈ nOrbit N y := by
  rw [nOrbit, Finset.mem_image]
  exact ⟨1, hN.1, rfl⟩

lemma nOrbit_card {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hN : IsAbelianNormalInStab G x N) (hsemi : ActsSemiregularlyOff N x)
    {y : X} (hy : y ≠ x) : (nOrbit N y).card = N.card :=
  Finset.card_image_of_injOn (N_injOn_apply hN hsemi hy)

lemma nOrbit_eq_of_mem_inter {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hN : IsAbelianNormalInStab G x N) {y₁ y₂ z : X}
    (hz₁ : z ∈ nOrbit N y₁) (hz₂ : z ∈ nOrbit N y₂) :
    nOrbit N y₁ = nOrbit N y₂ := by
  rw [nOrbit, Finset.mem_image] at hz₁ hz₂
  rcases hz₁ with ⟨h₁, hh₁, rfl⟩
  rcases hz₂ with ⟨h₂, hh₂, heq⟩
  ext w
  simp only [nOrbit, Finset.mem_image]
  constructor
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h * h₁⁻¹ * h₂, hN.2.2.1 _ (hN.2.2.1 h hh h₁⁻¹ (hN.2.2.2.1 h₁ hh₁)) h₂ hh₂, ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, heq, ← Equiv.Perm.mul_apply h₁⁻¹ h₁,
      inv_mul_cancel, Equiv.Perm.one_apply]
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h * h₂⁻¹ * h₁, hN.2.2.1 _ (hN.2.2.1 h hh h₂⁻¹ (hN.2.2.2.1 h₂ hh₂)) h₁ hh₁, ?_⟩
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← heq, ← Equiv.Perm.mul_apply h₂⁻¹ h₂,
      inv_mul_cancel, Equiv.Perm.one_apply]

lemma nOrbit_dvd_card_aux {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hN : IsAbelianNormalInStab G x N) (hsemi : ActsSemiregularlyOff N x) :
    ∀ n : ℕ, ∀ S : Finset X, S.card = n → x ∉ S →
      (∀ y ∈ S, nOrbit N y ⊆ S) → N.card ∣ S.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hSc hxS hSorb
    by_cases hSne : S.Nonempty
    · rcases hSne with ⟨y, hyS⟩
      have hyx : y ≠ x := fun h => hxS (h ▸ hyS)
      have horbS : nOrbit N y ⊆ S := hSorb y hyS
      let S' := S \ nOrbit N y
      have hS'card : S'.card + N.card = S.card := by
        have h1 : (S \ nOrbit N y).card + (nOrbit N y).card = S.card := by
          rw [Finset.card_sdiff_add_card_eq_card horbS]
        rwa [nOrbit_card hN hsemi hyx] at h1
      have hS'lt : S'.card < n := by
        have hNpos : 0 < N.card := Finset.card_pos.mpr ⟨1, hN.1⟩
        omega
      have hxS' : x ∉ S' := fun hx => hxS (Finset.mem_sdiff.mp hx).1
      have hS'orb : ∀ z ∈ S', nOrbit N z ⊆ S' := by
        intro z hzS' w hwz
        rw [Finset.mem_sdiff] at hzS' ⊢
        refine ⟨hSorb z hzS'.1 hwz, ?_⟩
        intro hwy
        have heq : nOrbit N z = nOrbit N y := nOrbit_eq_of_mem_inter hN hwz hwy
        exact hzS'.2 (heq ▸ mem_nOrbit_self hN z)
      have hdvd : N.card ∣ S'.card := ih S'.card hS'lt S' rfl hxS' hS'orb
      rw [← hS'card]
      exact Nat.dvd_add hdvd dvd_rfl
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]
      exact dvd_zero _

lemma part1_dvd {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hN : IsAbelianNormalInStab G x N) (hsemi : ActsSemiregularlyOff N x) :
    N.card ∣ Fintype.card X - 1 := by
  have hcard : (Finset.univ.erase x).card = Fintype.card X - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
  rw [← hcard]
  refine nOrbit_dvd_card_aux hN hsemi _ _ rfl (Finset.notMem_erase x Finset.univ) ?_
  intro y hy w hw
  rw [Finset.mem_erase] at hy ⊢
  rw [nOrbit, Finset.mem_image] at hw
  rcases hw with ⟨h, hh, rfl⟩
  exact ⟨N_apply_ne hN hh hy.1, Finset.mem_univ _⟩

lemma part1_odd {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hcard3 : 3 ≤ Fintype.card X)
    (hN : IsAbelianNormalInStab G x N) (hsemi : ActsSemiregularlyOff N x)
    (heven : Fintype.card X % 2 = 0) : N.card % 2 = 1 := by
  rcases part1_dvd hN hsemi with ⟨k, hk⟩
  have hodd : (Fintype.card X - 1) % 2 = 1 := by omega
  rw [hk] at hodd
  have hmul : (N.card % 2) * (k % 2) % 2 = 1 := by
    simpa [Nat.mul_mod] using hodd
  have hlt : N.card % 2 < 2 := Nat.mod_lt _ (by omega)
  have hklt : k % 2 < 2 := Nat.mod_lt _ (by omega)
  interval_cases h1 : N.card % 2 <;> interval_cases h2 : k % 2 <;> simp_all

lemma part1_ti {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hN : IsAbelianNormalInStab G x N) (hsemi : ActsSemiregularlyOff N x)
    {g : Equiv.Perm X} (hgx : g x ≠ x) :
    N ∩ conjSubgroup g N = {1} := by
  ext k
  simp only [Finset.mem_inter, conjSubgroup, Finset.mem_image, Finset.mem_singleton]
  constructor
  · rintro ⟨hkN, h, hhN, rfl⟩
    have hhx : h x = x := (mem_pointStab.mp (hN.2.1 hhN)).2
    have hfix : (g * h * g⁻¹) (g x) = g x := by
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply g⁻¹ g, inv_mul_cancel,
        Equiv.Perm.one_apply, hhx]
    exact hsemi _ hkN (g x) hgx hfix
  · rintro rfl
    exact ⟨hN.1, 1, hN.1, by simp⟩

lemma exists_transporter {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} (hcard3 : 3 ≤ Fintype.card X)
    (hDT : IsDoublyTransitive G) (x z : X) :
    ∃ g ∈ G.carrier, g x = z := by
  by_cases hzx : z = x
  · subst hzx
    exact ⟨1, G.one_mem, rfl⟩
  · have h1 : (Finset.univ.erase x).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
      omega
    have h2 : (Finset.univ.erase z).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ z), Finset.card_univ]
      omega
    rcases h1 with ⟨y, hy⟩
    rcases h2 with ⟨w, hw⟩
    rw [Finset.mem_erase] at hy hw
    rcases hDT x y z w hy.1.symm hw.1.symm with ⟨g, hgG, hgx, _⟩
    exact ⟨g, hgG, hgx⟩

lemma part1_card_bound {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hcard3 : 3 ≤ Fintype.card X) (hDT : IsDoublyTransitive G)
    (hN : IsAbelianNormalInStab G x N) (hsemi : ActsSemiregularlyOff N x) :
    Fintype.card X * (N.card - 1) + 1 ≤ G.carrier.card := by
  choose g hgG hgx using fun z : X => exists_transporter hcard3 hDT x z
  let C : X → Finset (Equiv.Perm X) := fun z => (conjSubgroup (g z) N).erase 1
  have hCsub : ∀ z : X, C z ⊆ G.carrier.erase 1 := by
    intro z k hk
    rw [Finset.mem_erase, conjSubgroup, Finset.mem_image] at hk
    rcases hk with ⟨hk1, h, hhN, rfl⟩
    rw [Finset.mem_erase]
    refine ⟨hk1, G.mul_mem _ _ (G.mul_mem _ _ (hgG z) (N_subset_carrier hN hhN)) (G.inv_mem _ (hgG z))⟩
  have hCcard : ∀ z : X, (C z).card = N.card - 1 := by
    intro z
    have h1mem : (1 : Equiv.Perm X) ∈ conjSubgroup (g z) N := by
      rw [conjSubgroup, Finset.mem_image]
      exact ⟨1, hN.1, by simp⟩
    have hinj : Set.InjOn (fun h : Equiv.Perm X => g z * h * (g z)⁻¹) N := by
      intro a _ b _ hab
      have h1 : g z * a = g z * b := mul_right_cancel hab
      exact mul_left_cancel h1
    rw [Finset.card_erase_of_mem h1mem, conjSubgroup, Finset.card_image_of_injOn hinj]
  have hCdisj : Set.PairwiseDisjoint (Finset.univ : Finset X) C := by
    intro z₁ _ z₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro k hk₁ hk₂
    rw [Finset.mem_erase, conjSubgroup, Finset.mem_image] at hk₁ hk₂
    rcases hk₁ with ⟨hk1, h₁, hh₁, rfl⟩
    rcases hk₂ with ⟨_, h₂, hh₂, heq⟩
    let u := (g z₁)⁻¹ * g z₂
    have hux : u x ≠ x := by
      intro hux
      apply hne
      calc
        z₁ = g z₁ x := (hgx z₁).symm
        _ = g z₁ (u x) := by rw [hux]
        _ = (g z₁ * u) x := (Equiv.Perm.mul_apply _ _ _).symm
        _ = g z₂ x := by simp [u]
        _ = z₂ := hgx z₂
    have hmem : h₁ ∈ N ∩ conjSubgroup u N := by
      rw [Finset.mem_inter]
      refine ⟨hh₁, ?_⟩
      rw [conjSubgroup, Finset.mem_image]
      refine ⟨h₂, hh₂, ?_⟩
      calc
        u * h₂ * u⁻¹ = (g z₁)⁻¹ * (g z₂ * h₂ * (g z₂)⁻¹) * g z₁ := by simp [u, mul_assoc]
        _ = (g z₁)⁻¹ * (g z₁ * h₁ * (g z₁)⁻¹) * g z₁ := by rw [heq]
        _ = h₁ := by group
    rw [part1_ti hN hsemi hux, Finset.mem_singleton] at hmem
    apply hk1
    rw [hmem]
    simp
  have hbi : (Finset.univ.biUnion C).card = Fintype.card X * (N.card - 1) := by
    rw [Finset.card_biUnion hCdisj]
    simp [hCcard]
  have hsub : Finset.univ.biUnion C ⊆ G.carrier.erase 1 := by
    intro k hk
    rw [Finset.mem_biUnion] at hk
    rcases hk with ⟨z, _, hkz⟩
    exact hCsub z hkz
  have hle : (Finset.univ.biUnion C).card ≤ (G.carrier.erase 1).card := Finset.card_le_card hsub
  rw [hbi, Finset.card_erase_of_mem G.one_mem] at hle
  have hpos : 1 ≤ G.carrier.card := Finset.card_pos.mpr ⟨1, G.one_mem⟩
  omega

lemma part2_inter {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hN : IsAbelianNormalInStab G x N) (hsemi : ActsSemiregularlyOff N x)
    {y : X} (hy : y ≠ x) :
    N ∩ twoPointStab G x y = {1} := by
  ext h
  simp only [Finset.mem_inter, mem_twoPointStab, Finset.mem_singleton]
  constructor
  · rintro ⟨hhN, _, _, hhy⟩
    exact hsemi h hhN y hy hhy
  · rintro rfl
    exact ⟨hN.1, G.one_mem, rfl, rfl⟩

lemma part2_card_stab {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hN : IsAbelianNormalInStab G x N) (hreg : ActsRegularlyOff N x)
    {y : X} (hy : y ≠ x) :
    (pointStab G x).card = N.card * (twoPointStab G x y).card := by
  have him : (N ×ˢ twoPointStab G x y).image (fun p : Equiv.Perm X × Equiv.Perm X => p.1 * p.2) =
      pointStab G x := by
    ext g
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
    constructor
    · rintro ⟨h, k, ⟨hhN, hk⟩, rfl⟩
      exact pointStab_mul_mem (hN.2.1 hhN) (twoPointStab_subset_pointStab hk)
    · intro hg
      have hgx : g x = x := (mem_pointStab.mp hg).2
      have hgy : g y ≠ x := by
        intro heq
        apply hy
        exact g.injective (heq.trans hgx.symm)
      rcases hreg.2 y (g y) hy hgy with ⟨h, hhN, hhy⟩
      refine ⟨h, h⁻¹ * g, ⟨hhN, ?_⟩, by group⟩
      rw [mem_twoPointStab]
      have hG : g ∈ G.carrier := (mem_pointStab.mp hg).1
      have hhG : h ∈ G.carrier := N_subset_carrier hN hhN
      have hhx : h x = x := (mem_pointStab.mp (hN.2.1 hhN)).2
      refine ⟨G.mul_mem _ _ (G.inv_mem _ hhG) hG, ?_, ?_⟩
      · calc
          (h⁻¹ * g) x = h⁻¹ (g x) := Equiv.Perm.mul_apply _ _ _
          _ = h⁻¹ (h x) := by rw [hgx, hhx]
          _ = (h⁻¹ * h) x := (Equiv.Perm.mul_apply _ _ _).symm
          _ = x := by simp
      · calc
          (h⁻¹ * g) y = h⁻¹ (g y) := Equiv.Perm.mul_apply _ _ _
          _ = h⁻¹ (h y) := by rw [hhy]
          _ = (h⁻¹ * h) y := (Equiv.Perm.mul_apply _ _ _).symm
          _ = y := by simp
  have hinj : Set.InjOn (fun p : Equiv.Perm X × Equiv.Perm X => p.1 * p.2)
      (N ×ˢ twoPointStab G x y) := by
    rintro ⟨h₁, k₁⟩ hp₁ ⟨h₂, k₂⟩ hp₂ heq
    dsimp only at heq
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe] at hp₁ hp₂
    have heq' : h₂⁻¹ * h₁ = k₂ * k₁⁻¹ := by
      calc
        h₂⁻¹ * h₁ = h₂⁻¹ * (h₁ * k₁) * k₁⁻¹ := by group
        _ = h₂⁻¹ * (h₂ * k₂) * k₁⁻¹ := by rw [heq]
        _ = k₂ * k₁⁻¹ := by group
    have hmem : h₂⁻¹ * h₁ ∈ N ∩ twoPointStab G x y := by
      rw [Finset.mem_inter]
      refine ⟨hN.2.2.1 _ (hN.2.2.2.1 _ hp₂.1) _ hp₁.1, ?_⟩
      rw [heq']
      exact twoPointStab_mul_mem hp₂.2 (twoPointStab_inv_mem hp₁.2)
    rw [part2_inter hN hreg.1 hy, Finset.mem_singleton] at hmem
    have hh : h₁ = h₂ := (inv_mul_eq_one.mp hmem).symm
    subst hh
    have hk : k₁ = k₂ := mul_left_cancel heq
    subst hk
    rfl
  rw [← him, Finset.card_image_of_injOn (by simpa [Finset.coe_product] using hinj),
    Finset.card_product]

lemma part2_fixSet_card {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hN : IsAbelianNormalInStab G x N) (hreg : ActsRegularlyOff N x)
    {y : X} (hy : y ≠ x) {g : Equiv.Perm X} (hg : g ∈ twoPointStab G x y) :
    (fixSet g).card = 1 + (N.filter (fun h => g * h * g⁻¹ = h)).card := by
  have hg_stab : g ∈ pointStab G x := twoPointStab_subset_pointStab hg
  have hgx : g x = x := (mem_twoPointStab.mp hg).2.1
  have hgy : g y = y := (mem_twoPointStab.mp hg).2.2
  have hxfix : x ∈ fixSet g := by simp [fixSet, hgx]
  have hcard_fix : (fixSet g).card = 1 + ((fixSet g).erase x).card := by
    have := Finset.card_erase_add_one hxfix
    omega
  rw [hcard_fix]
  congr 1
  have him : (N.filter (fun h => g * h * g⁻¹ = h)).image (fun h => h y) =
      (fixSet g).erase x := by
    ext z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase, fixSet, Finset.mem_univ,
      true_and]
    constructor
    · rintro ⟨h, ⟨hhN, hcomm⟩, rfl⟩
      refine ⟨N_apply_ne hN hhN hy, ?_⟩
      have hgh : g * h = h * g := mul_inv_eq_iff_eq_mul.mp hcomm
      calc
        g (h y) = (g * h) y := (Equiv.Perm.mul_apply _ _ _).symm
        _ = (h * g) y := by rw [hgh]
        _ = h (g y) := Equiv.Perm.mul_apply _ _ _
        _ = h y := by rw [hgy]
    · rintro ⟨hzx, hgz⟩
      rcases hreg.2 y z hy hzx with ⟨h, hhN, rfl⟩
      refine ⟨h, ⟨hhN, ?_⟩, rfl⟩
      have hconjN : g * h * g⁻¹ ∈ N := hN.2.2.2.2.2 g hg_stab h hhN
      have hginvy : g⁻¹ y = y := by
        calc
          g⁻¹ y = g⁻¹ (g y) := by rw [hgy]
          _ = y := g.left_inv y
      have heq : (g * h * g⁻¹) y = h y := by
        rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hginvy, hgz]
      exact N_injOn_apply hN hreg.1 hy hconjN hhN heq
  have hinj : Set.InjOn (fun h : Equiv.Perm X => h y) (N.filter (fun h => g * h * g⁻¹ = h)) := by
    intro h₁ hh₁ h₂ hh₂ heq
    rw [Finset.coe_filter, Set.mem_setOf_eq] at hh₁ hh₂
    exact N_injOn_apply hN hreg.1 hy hh₁.1 hh₂.1 heq
  rw [← him, Finset.card_image_of_injOn hinj]

lemma part2_centralizer {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hcard3 : 3 ≤ Fintype.card X)
    (hN : IsAbelianNormalInStab G x N) (hreg : ActsRegularlyOff N x)
    {g : Equiv.Perm X} (hg : g ∈ pointStab G x) (hcent : ∀ h ∈ N, g * h = h * g) :
    g ∈ N := by
  have h1 : (Finset.univ.erase x).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ]
    omega
  rcases h1 with ⟨y, hy⟩
  rw [Finset.mem_erase] at hy
  have hyx : y ≠ x := hy.1
  have hgx : g x = x := (mem_pointStab.mp hg).2
  have hgy : g y ≠ x := by
    intro heq
    apply hyx
    exact g.injective (heq.trans hgx.symm)
  rcases hreg.2 y (g y) hyx hgy with ⟨h₀, hh₀N, hh₀y⟩
  let k := h₀⁻¹ * g
  have hkx : k x = x := by
    have hh₀x : h₀ x = x := (mem_pointStab.mp (hN.2.1 hh₀N)).2
    calc
      k x = h₀⁻¹ (g x) := Equiv.Perm.mul_apply _ _ _
      _ = h₀⁻¹ (h₀ x) := by rw [hgx, hh₀x]
      _ = (h₀⁻¹ * h₀) x := (Equiv.Perm.mul_apply _ _ _).symm
      _ = x := by simp
  have hky : k y = y := by
    rw [Equiv.Perm.mul_apply, ← hh₀y, ← Equiv.Perm.mul_apply h₀⁻¹ h₀, inv_mul_cancel,
      Equiv.Perm.one_apply]
  have hk_comm : ∀ h ∈ N, k * h = h * k := by
    intro h hhN
    have hh₀invN : h₀⁻¹ ∈ N := hN.2.2.2.1 h₀ hh₀N
    calc
      k * h = h₀⁻¹ * (g * h) := by simp [k, mul_assoc]
      _ = h₀⁻¹ * (h * g) := by rw [hcent h hhN]
      _ = (h₀⁻¹ * h) * g := by simp [mul_assoc]
      _ = (h * h₀⁻¹) * g := by rw [hN.2.2.2.2.1 _ hh₀invN h hhN]
      _ = h * k := by simp [k, mul_assoc]
  have hk1 : k = 1 := by
    apply Equiv.Perm.ext
    intro z
    by_cases hzx : z = x
    · subst hzx; exact hkx
    · rcases hreg.2 y z hyx hzx with ⟨h, hhN, rfl⟩
      calc
        k (h y) = (k * h) y := (Equiv.Perm.mul_apply _ _ _).symm
        _ = (h * k) y := by rw [hk_comm h hhN]
        _ = h (k y) := Equiv.Perm.mul_apply _ _ _
        _ = h y := by rw [hky]
  have hg_eq : g = h₀ := by
    dsimp only [k] at hk1
    calc
      g = h₀ * (h₀⁻¹ * g) := by group
      _ = h₀ * 1 := by rw [hk1]
      _ = h₀ := mul_one h₀
  rw [hg_eq]
  exact hh₀N

lemma even_card_of_fp_free_involution {α : Type*} [DecidableEq α]
    (f : α → α) (hf_inv : ∀ a, f (f a) = a) :
    ∀ n : ℕ, ∀ S : Finset α, S.card = n →
      (∀ a ∈ S, f a ∈ S) → (∀ a ∈ S, f a ≠ a) → S.card % 2 = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro S hSc hScl hSfp
    by_cases hSne : S.Nonempty
    · rcases hSne with ⟨a, haS⟩
      have hfaS : f a ∈ S := hScl a haS
      have hfa_ne : f a ≠ a := hSfp a haS
      let S' := (S.erase a).erase (f a)
      have hfa_mem_erase : f a ∈ S.erase a := Finset.mem_erase.mpr ⟨hfa_ne, hfaS⟩
      have hS'card : S'.card + 2 = S.card := by
        have h1 : S'.card + 1 = (S.erase a).card := Finset.card_erase_add_one hfa_mem_erase
        have h2 : (S.erase a).card + 1 = S.card := Finset.card_erase_add_one haS
        omega
      have hS'lt : S'.card < n := by omega
      have hS'cl : ∀ b ∈ S', f b ∈ S' := by
        intro b hbS'
        rw [Finset.mem_erase, Finset.mem_erase] at hbS' ⊢
        refine ⟨fun heq => hbS'.2.1 (by rw [← hf_inv b, heq, hf_inv a]),
          fun heq => hbS'.1 (by rw [← hf_inv b, heq]),
          hScl b hbS'.2.2⟩
      have hS'fp : ∀ b ∈ S', f b ≠ b := by
        intro b hbS'
        rw [Finset.mem_erase, Finset.mem_erase] at hbS'
        exact hSfp b hbS'.2.2
      have heven : S'.card % 2 = 0 := ih S'.card hS'lt S' rfl hS'cl hS'fp
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSne, Finset.card_empty]

lemma part3_even_and_not_mem {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hcard3 : 3 ≤ Fintype.card X)
    (hN : IsAbelianNormalInStab G x N) (hsemi : ActsSemiregularlyOff N x)
    (heven : Fintype.card X % 2 = 0)
    {t : Equiv.Perm X} (ht1 : t ≠ 1) (ht2 : t * t = 1) :
    (fixSet t).card % 2 = 0 ∧ t ∉ N := by
  have htinv : ∀ z : X, t (t z) = z := by
    intro z
    rw [← Equiv.Perm.mul_apply, ht2, Equiv.Perm.one_apply]
  have hcompl_even : (Finset.univ \ fixSet t).card % 2 = 0 := by
    refine even_card_of_fp_free_involution t htinv _ _ rfl ?_ ?_
    · intro z hz
      rw [Finset.mem_sdiff, fixSet, Finset.mem_filter] at hz ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      intro hfix
      apply hz.2
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [htinv] at hfix
      exact hfix.2.symm
    · intro z hz
      rw [Finset.mem_sdiff, fixSet, Finset.mem_filter] at hz
      intro hfix
      exact hz.2 ⟨Finset.mem_univ _, hfix⟩
  have hsum : (fixSet t).card + (Finset.univ \ fixSet t).card = Fintype.card X := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (Finset.subset_univ _), Finset.card_univ]
  have hfix_even : (fixSet t).card % 2 = 0 := by omega
  refine ⟨hfix_even, ?_⟩
  intro htN
  have hN_even : N.card % 2 = 0 := by
    refine even_card_of_fp_free_involution (fun h => t * h)
      (fun h => by rw [← mul_assoc, ht2, one_mul]) _ _ rfl ?_ ?_
    · intro h hh
      exact hN.2.2.1 t htN h hh
    · intro h hh heq
      apply ht1
      exact mul_right_cancel (heq.trans (one_mul h).symm)
  have hN_odd : N.card % 2 = 1 := part1_odd hcard3 hN hsemi heven
  omega

lemma part3_involution_inverts {X : Type*} [Fintype X] [DecidableEq X]
    {G : FinPermGroup X} {x : X} {N : Finset (Equiv.Perm X)}
    (hcard3 : 3 ≤ Fintype.card X)
    (hN : IsAbelianNormalInStab G x N) (hreg : ActsRegularlyOff N x)
    (heven : Fintype.card X % 2 = 0)
    {t : Equiv.Perm X} (ht : t ∈ pointStab G x) (ht1 : t ≠ 1) (ht2 : t * t = 1)
    (hle : (fixSet t).card ≤ 2) :
    (fixSet t).card = 2 ∧ ∀ h ∈ N, t * h * t⁻¹ = h⁻¹ := by
  have htx : t x = x := (mem_pointStab.mp ht).2
  have hxfix : x ∈ fixSet t := by simp [fixSet, htx]
  have hpos : 1 ≤ (fixSet t).card := Finset.card_pos.mpr ⟨x, hxfix⟩
  have heven_fix : (fixSet t).card % 2 = 0 :=
    (part3_even_and_not_mem hcard3 hN hreg.1 heven ht1 ht2).1
  have hcard2 : (fixSet t).card = 2 := by omega
  refine ⟨hcard2, ?_⟩
  have herase1 : ((fixSet t).erase x).card = 1 := by
    have := Finset.card_erase_add_one hxfix
    omega
  have hne : ((fixSet t).erase x).Nonempty := Finset.card_pos.mp (by omega)
  rcases hne with ⟨y, hy⟩
  rw [Finset.mem_erase, fixSet, Finset.mem_filter] at hy
  have hyx : y ≠ x := hy.1
  have hty : t y = y := hy.2.2
  have ht2pt : t ∈ twoPointStab G x y := by
    rw [mem_twoPointStab]
    exact ⟨(mem_pointStab.mp ht).1, htx, hty⟩
  have hfix_formula := part2_fixSet_card hN hreg hyx ht2pt
  rw [hcard2] at hfix_formula
  have hcent1 : (N.filter (fun h => t * h * t⁻¹ = h)).card = 1 := by omega
  have h1mem : (1 : Equiv.Perm X) ∈ N.filter (fun h => t * h * t⁻¹ = h) := by
    simp [hN.1]
  have hcent_eq_one : ∀ u ∈ N.filter (fun h => t * h * t⁻¹ = h), u = 1 := by
    intro u hu
    by_contra hu1
    have h2 : ({1, u} : Finset (Equiv.Perm X)) ⊆ N.filter (fun h => t * h * t⁻¹ = h) := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hcard_le := Finset.card_le_card h2
    rw [Finset.card_pair (Ne.symm hu1), hcent1] at hcard_le
    omega
  intro h hhN
  have htinv : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht2
  let k := h * (t * h * t⁻¹)
  have hconj : t * h * t⁻¹ ∈ N := hN.2.2.2.2.2 t ht h hhN
  have hkN : k ∈ N := hN.2.2.1 h hhN _ hconj
  have hkconj : t * k * t⁻¹ = k := by
    have h1 : t * k * t⁻¹ = (t * h * t⁻¹) * h := by
      simp only [k, htinv]
      calc
        t * (h * (t * h * t)) * t = t * h * (t * h * (t * t)) := by simp only [mul_assoc]
        _ = t * h * (t * h) := by rw [ht2, mul_one]
        _ = (t * h * t) * h := by simp only [mul_assoc]
    rw [h1]
    exact hN.2.2.2.2.1 _ hconj h hhN
  have hk1 : k = 1 := hcent_eq_one k (Finset.mem_filter.mpr ⟨hkN, hkconj⟩)
  exact (inv_eq_of_mul_eq_one_right hk1).symm

def affPerm {K : Type*} [Field K] (a b : K) (ha : a ≠ 0) : Equiv.Perm (Option K) where
  toFun
    | none => none
    | some x => some (a * x + b)
  invFun
    | none => none
    | some y => some (a⁻¹ * (y - b))
  left_inv
    | none => rfl
    | some x => by
      simp only [Option.some.injEq]
      field_simp
      ring
  right_inv
    | none => rfl
    | some y => by
      simp only [Option.some.injEq]
      field_simp
      ring

def fracPerm {K : Type*} [Field K] [DecidableEq K]
    (u v w : K) (hv : v ≠ 0) : Equiv.Perm (Option K) where
  toFun
    | none => some u
    | some x => if x + w = 0 then none else some (u + v / (x + w))
  invFun
    | none => some (-w)
    | some y => if y - u = 0 then none else some (-w + v / (y - u))
  left_inv
    | none => by simp
    | some x => by
      by_cases hx : x + w = 0
      · simp only [hx, ↓reduceIte, Option.some.injEq]
        exact (eq_neg_of_add_eq_zero_left hx).symm
      · have hne : u + v / (x + w) - u ≠ 0 := by
          rw [add_sub_cancel_left]
          exact div_ne_zero hv hx
        simp only [hx, ↓reduceIte, hne, Option.some.injEq]
        have h1 : u + v / (x + w) - u = v / (x + w) := by ring
        rw [h1, div_div_eq_mul_div, mul_div_cancel_left₀ _ hv]
        ring
  right_inv
    | none => by simp
    | some y => by
      by_cases hy : y - u = 0
      · simp only [hy, ↓reduceIte, Option.some.injEq]
        exact (sub_eq_zero.mp hy).symm
      · have hne : -w + v / (y - u) + w ≠ 0 := by
          have : -w + v / (y - u) + w = v / (y - u) := by ring
          rw [this]
          exact div_ne_zero hv hy
        simp only [hy, ↓reduceIte, hne, Option.some.injEq]
        have h1 : -w + v / (y - u) + w = v / (y - u) := by ring
        rw [h1, div_div_eq_mul_div, mul_div_cancel_left₀ _ hv]
        ring

def IsMobius {K : Type*} [Field K] [DecidableEq K] (g : Equiv.Perm (Option K)) : Prop :=
  (∃ a b : K, ∃ ha : a ≠ 0, g = affPerm a b ha) ∨
  (∃ u v w : K, ∃ hv : v ≠ 0, g = fracPerm u v w hv)

lemma affPerm_one {K : Type*} [Field K] :
    (1 : Equiv.Perm (Option K)) = affPerm (1 : K) 0 one_ne_zero := by
  ext z
  cases z <;> simp [affPerm]

lemma affPerm_inv {K : Type*} [Field K] (a b : K) (ha : a ≠ 0) :
    (affPerm a b ha)⁻¹ = affPerm a⁻¹ (-(a⁻¹ * b)) (inv_ne_zero ha) := by
  ext z
  cases z
  · rfl
  · simp [affPerm, Equiv.Perm.inv_def]
    ring

lemma fracPerm_inv {K : Type*} [Field K] [DecidableEq K]
    (u v w : K) (hv : v ≠ 0) :
    (fracPerm u v w hv)⁻¹ = fracPerm (-w) v (-u) hv := by
  ext z
  cases z
  · rfl
  · simp [fracPerm, Equiv.Perm.inv_def, sub_eq_add_neg]

lemma affPerm_mul_affPerm {K : Type*} [Field K]
    (a₁ b₁ : K) (ha₁ : a₁ ≠ 0) (a₂ b₂ : K) (ha₂ : a₂ ≠ 0) :
    affPerm a₁ b₁ ha₁ * affPerm a₂ b₂ ha₂ =
      affPerm (a₁ * a₂) (a₁ * b₂ + b₁) (mul_ne_zero ha₁ ha₂) := by
  ext z
  cases z
  · rfl
  · simp [affPerm, Equiv.Perm.mul_apply]
    ring

lemma affPerm_mul_fracPerm {K : Type*} [Field K] [DecidableEq K]
    (a₁ b₁ : K) (ha₁ : a₁ ≠ 0) (u₂ v₂ w₂ : K) (hv₂ : v₂ ≠ 0) :
    affPerm a₁ b₁ ha₁ * fracPerm u₂ v₂ w₂ hv₂ =
      fracPerm (a₁ * u₂ + b₁) (a₁ * v₂) w₂ (mul_ne_zero ha₁ hv₂) := by
  ext z
  cases z with
  | none => simp [affPerm, fracPerm, Equiv.Perm.mul_apply]
  | some x =>
    by_cases hx : x + w₂ = 0
    · simp [affPerm, fracPerm, Equiv.Perm.mul_apply, hx]
    · simp only [affPerm, fracPerm, Equiv.Perm.mul_apply, hx, ↓reduceIte, Equiv.coe_fn_mk,
        Option.some.injEq]
      ring

lemma fracPerm_mul_affPerm {K : Type*} [Field K] [DecidableEq K]
    (u₁ v₁ w₁ : K) (hv₁ : v₁ ≠ 0) (a₂ b₂ : K) (ha₂ : a₂ ≠ 0) :
    fracPerm u₁ v₁ w₁ hv₁ * affPerm a₂ b₂ ha₂ =
      fracPerm u₁ (v₁ / a₂) ((b₂ + w₁) / a₂) (div_ne_zero hv₁ ha₂) := by
  apply Equiv.Perm.ext
  intro z
  cases z with
  | none => simp [affPerm, fracPerm, Equiv.Perm.mul_apply]
  | some x =>
    have hmul : a₂ * (x + (b₂ + w₁) / a₂) = a₂ * x + b₂ + w₁ := by
      rw [mul_add, mul_div_cancel₀ _ ha₂]
      ring
    have hiff : a₂ * x + b₂ + w₁ = 0 ↔ x + (b₂ + w₁) / a₂ = 0 := by
      rw [← hmul, mul_eq_zero, or_iff_right ha₂]
    by_cases hx : x + (b₂ + w₁) / a₂ = 0
    · have hx' : a₂ * x + b₂ + w₁ = 0 := hiff.mpr hx
      simp [affPerm, fracPerm, Equiv.Perm.mul_apply, hx, hx']
    · have hx' : a₂ * x + b₂ + w₁ ≠ 0 := mt hiff.mp hx
      simp only [affPerm, fracPerm, Equiv.Perm.mul_apply, hx, hx', ↓reduceIte, Equiv.coe_fn_mk,
        Option.some.injEq]
      rw [div_div, hmul]

lemma fracPerm_mul_fracPerm {K : Type*} [Field K] [DecidableEq K]
    (u₁ v₁ w₁ : K) (hv₁ : v₁ ≠ 0) (u₂ v₂ w₂ : K) (hv₂ : v₂ ≠ 0) :
    IsMobius (fracPerm u₁ v₁ w₁ hv₁ * fracPerm u₂ v₂ w₂ hv₂) := by
  by_cases hs : u₂ + w₁ = 0
  · refine Or.inl ⟨v₁ / v₂, u₁ + (v₁ / v₂) * w₂, div_ne_zero hv₁ hv₂, ?_⟩
    apply Equiv.Perm.ext
    intro z
    cases z with
    | none =>
      have hw1 : u₂ + w₁ = 0 := hs
      simp [fracPerm, affPerm, Equiv.Perm.mul_apply, hw1]
    | some x =>
      by_cases hx : x + w₂ = 0
      · have hxval : x = -w₂ := eq_neg_of_add_eq_zero_left hx
        simp [fracPerm, affPerm, Equiv.Perm.mul_apply, hx]
        rw [hxval]
        ring
      · have hdenom : u₂ + v₂ / (x + w₂) + w₁ ≠ 0 := by
          have : u₂ + v₂ / (x + w₂) + w₁ = (u₂ + w₁) + v₂ / (x + w₂) := by ring
          rw [this, hs, zero_add]
          exact div_ne_zero hv₂ hx
        simp only [fracPerm, affPerm, Equiv.Perm.mul_apply, hx, hdenom, ↓reduceIte,
          Equiv.coe_fn_mk, Option.some.injEq]
        have heq : u₂ + v₂ / (x + w₂) + w₁ = v₂ / (x + w₂) := by
          linear_combination hs
        rw [heq]
        field_simp
        ring
  · let s := u₂ + w₁
    have hs' : s ≠ 0 := hs
    refine Or.inr ⟨u₁ + v₁ / s, -(v₁ * v₂ / s ^ 2), w₂ + v₂ / s,
      neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hv₁ hv₂) (pow_ne_zero 2 hs')), ?_⟩
    apply Equiv.Perm.ext
    intro z
    cases z with
    | none =>
      simp [fracPerm, Equiv.Perm.mul_apply, hs', s]
    | some x =>
      by_cases hx : x + w₂ = 0
      · have hden2 : x + (w₂ + v₂ / s) ≠ 0 := by
          have : x + (w₂ + v₂ / s) = (x + w₂) + v₂ / s := by ring
          rw [this, hx, zero_add]
          exact div_ne_zero hv₂ hs'
        simp only [fracPerm, Equiv.Perm.mul_apply, hx, hden2, ↓reduceIte, Equiv.coe_fn_mk,
          Option.some.injEq]
        have : x + (w₂ + v₂ / s) = v₂ / s := by linear_combination hx
        rw [this]
        field_simp
        ring
      · have hiff : u₂ + v₂ / (x + w₂) + w₁ = 0 ↔ x + (w₂ + v₂ / s) = 0 := by
          have hmul : (u₂ + v₂ / (x + w₂) + w₁) * (x + w₂) = s * (x + (w₂ + v₂ / s)) := by
            simp only [s]
            field_simp
            ring
          constructor
          · intro h0
            have : s * (x + (w₂ + v₂ / s)) = 0 := by rw [← hmul, h0, zero_mul]
            exact (mul_eq_zero.mp this).resolve_left hs'
          · intro h0
            have : (u₂ + v₂ / (x + w₂) + w₁) * (x + w₂) = 0 := by rw [hmul, h0, mul_zero]
            exact (mul_eq_zero.mp this).resolve_right hx
        by_cases h0 : x + (w₂ + v₂ / s) = 0
        · have h0' : u₂ + v₂ / (x + w₂) + w₁ = 0 := hiff.mpr h0
          simp [fracPerm, Equiv.Perm.mul_apply, hx, h0, h0']
        · have h0' : u₂ + v₂ / (x + w₂) + w₁ ≠ 0 := mt hiff.mp h0
          simp only [fracPerm, Equiv.Perm.mul_apply, hx, h0, h0', ↓reduceIte, Equiv.coe_fn_mk,
            Option.some.injEq]
          simp only [s]
          have hne_sum : (u₂ + w₁) * (x + w₂) + v₂ ≠ 0 := by
            intro hc
            apply h0'
            have : u₂ + v₂ / (x + w₂) + w₁ = ((u₂ + w₁) * (x + w₂) + v₂) / (x + w₂) := by
              field_simp
              ring
            rw [this, hc, zero_div]
          have hL : u₂ + v₂ / (x + w₂) + w₁ = ((u₂ + w₁) * (x + w₂) + v₂) / (x + w₂) := by
            field_simp [hx]
            ring
          have hR : x + (w₂ + v₂ / (u₂ + w₁)) = ((u₂ + w₁) * (x + w₂) + v₂) / (u₂ + w₁) := by
            field_simp [hs']
            ring
          rw [hL, hR]
          field_simp [hne_sum, hs']
          ring

lemma isMobius_one {K : Type*} [Field K] [DecidableEq K] :
    IsMobius (1 : Equiv.Perm (Option K)) :=
  Or.inl ⟨1, 0, one_ne_zero, affPerm_one⟩

lemma isMobius_inv {K : Type*} [Field K] [DecidableEq K]
    {g : Equiv.Perm (Option K)} (hg : IsMobius g) : IsMobius g⁻¹ := by
  rcases hg with ⟨a, b, ha, rfl⟩ | ⟨u, v, w, hv, rfl⟩
  · exact Or.inl ⟨a⁻¹, -(a⁻¹ * b), inv_ne_zero ha, affPerm_inv a b ha⟩
  · exact Or.inr ⟨-w, v, -u, hv, fracPerm_inv u v w hv⟩

lemma isMobius_mul {K : Type*} [Field K] [DecidableEq K]
    {g h : Equiv.Perm (Option K)} (hg : IsMobius g) (hh : IsMobius h) :
    IsMobius (g * h) := by
  rcases hg with ⟨a₁, b₁, ha₁, rfl⟩ | ⟨u₁, v₁, w₁, hv₁, rfl⟩ <;>
  rcases hh with ⟨a₂, b₂, ha₂, rfl⟩ | ⟨u₂, v₂, w₂, hv₂, rfl⟩
  · exact Or.inl ⟨a₁ * a₂, a₁ * b₂ + b₁, mul_ne_zero ha₁ ha₂, affPerm_mul_affPerm _ _ _ _ _ _⟩
  · exact Or.inr ⟨a₁ * u₂ + b₁, a₁ * v₂, w₂, mul_ne_zero ha₁ hv₂, affPerm_mul_fracPerm _ _ _ _ _ _ _⟩
  · exact Or.inr ⟨u₁, v₁ / a₂, (b₂ + w₁) / a₂, div_ne_zero hv₁ ha₂, fracPerm_mul_affPerm _ _ _ _ _ _ _⟩
  · exact fracPerm_mul_fracPerm _ _ _ _ _ _ _ _

lemma part4_realization (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (hodd : Fintype.card K % 2 = 1) :
    ∃ (G : FinPermGroup (Option K)) (N : Finset (Equiv.Perm (Option K))),
      Fintype.card (Option K) = Fintype.card K + 1 ∧
      N.card = Fintype.card K ∧
      IsDoublyTransitive G ∧
      IsAbelianNormalInStab G none N ∧
      ActsRegularlyOff N none ∧
      ∃ t ∈ pointStab G none, t ≠ 1 ∧ t * t = 1 ∧ (fixSet t).card = 2 := by
  classical
  let G : FinPermGroup (Option K) :=
    { carrier := Finset.univ.filter (fun g => IsMobius g)
      one_mem := Finset.mem_filter.mpr ⟨Finset.mem_univ _, isMobius_one⟩
      mul_mem := fun g h hg hh =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          isMobius_mul (Finset.mem_filter.mp hg).2 (Finset.mem_filter.mp hh).2⟩
      inv_mem := fun g hg =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          isMobius_inv (Finset.mem_filter.mp hg).2⟩ }
  let trans : K → Equiv.Perm (Option K) := fun b => affPerm 1 b one_ne_zero
  let N : Finset (Equiv.Perm (Option K)) := Finset.univ.image trans
  have htrans_inj : Function.Injective trans := by
    intro b₁ b₂ heq
    have := congrArg (fun p => p (some 0)) heq
    simpa [trans, affPerm] using this
  have hN_card : N.card = Fintype.card K := by
    rw [Finset.card_image_of_injective _ htrans_inj, Finset.card_univ]
  have htrans_mul : ∀ a b : K, trans a * trans b = trans (a + b) := by
    intro a b
    apply Equiv.Perm.ext
    intro z
    cases z <;> simp [trans, affPerm, Equiv.Perm.mul_apply]
    ring
  have htrans_one : trans 0 = 1 := by
    apply Equiv.Perm.ext
    intro z
    cases z <;> simp [trans, affPerm]
  have htrans_inv : ∀ a : K, (trans a)⁻¹ = trans (-a) := by
    intro a
    apply inv_eq_of_mul_eq_one_right
    rw [htrans_mul, add_neg_cancel, htrans_one]
  have hN_sub : N ⊆ pointStab G none := by
    intro h hh
    rw [Finset.mem_image] at hh
    rcases hh with ⟨b, _, rfl⟩
    rw [mem_pointStab]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨1, b, one_ne_zero, rfl⟩⟩, rfl⟩
  have hN_abnorm : IsAbelianNormalInStab G none N := by
    refine ⟨?_, hN_sub, ?_, ?_, ?_, ?_⟩
    · rw [Finset.mem_image]
      exact ⟨0, Finset.mem_univ _, htrans_one⟩
    · intro a ha b hb
      rw [Finset.mem_image] at ha hb ⊢
      rcases ha with ⟨a', _, rfl⟩
      rcases hb with ⟨b', _, rfl⟩
      exact ⟨a' + b', Finset.mem_univ _, (htrans_mul a' b').symm⟩
    · intro a ha
      rw [Finset.mem_image] at ha ⊢
      rcases ha with ⟨a', _, rfl⟩
      exact ⟨-a', Finset.mem_univ _, (htrans_inv a').symm⟩
    · intro a ha b hb
      rw [Finset.mem_image] at ha hb
      rcases ha with ⟨a', _, rfl⟩
      rcases hb with ⟨b', _, rfl⟩
      rw [htrans_mul, htrans_mul, add_comm]
    · intro g hg h hh
      rw [mem_pointStab] at hg
      have hmob : IsMobius g := (Finset.mem_filter.mp hg.1).2
      have hgnone : g none = none := hg.2
      have haff : ∃ a c : K, ∃ ha : a ≠ 0, g = affPerm a c ha := by
        rcases hmob with ⟨a, c, ha, rfl⟩ | ⟨u, v, w, hv, rfl⟩
        · exact ⟨a, c, ha, rfl⟩
        · simp [fracPerm] at hgnone
      rcases haff with ⟨a, c, ha, rfl⟩
      rw [Finset.mem_image] at hh ⊢
      rcases hh with ⟨b, _, rfl⟩
      refine ⟨a * b, Finset.mem_univ _, ?_⟩
      apply Equiv.Perm.ext
      intro z
      cases z
      · rfl
      · simp [trans, affPerm, Equiv.Perm.mul_apply, Equiv.Perm.inv_def]
        field_simp
        ring
  have hN_reg : ActsRegularlyOff N none := by
    refine ⟨?_, ?_⟩
    · intro h hh y hy hhy
      rw [Finset.mem_image] at hh
      rcases hh with ⟨b, _, rfl⟩
      cases y with
      | none => exact absurd rfl hy
      | some x =>
        simp only [trans, affPerm, Equiv.coe_fn_mk, Option.some.injEq, one_mul] at hhy
        have hb0 : b = 0 := by linear_combination hhy
        rw [hb0, htrans_one]
    · intro y z hy hz
      cases y with
      | none => exact absurd rfl hy
      | some x₁ =>
        cases z with
        | none => exact absurd rfl hz
        | some x₂ =>
          refine ⟨trans (x₂ - x₁), Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩, ?_⟩
          simp [trans, affPerm]
  have hpair_map : ∀ z₁ z₂ : Option K, z₁ ≠ z₂ →
      ∃ g ∈ G.carrier, g none = z₁ ∧ g (some 0) = z₂ := by
    intro z₁ z₂ hne
    cases z₁ with
    | none =>
      cases z₂ with
      | none => exact absurd rfl hne
      | some b =>
        refine ⟨trans b, (mem_pointStab.mp (hN_sub (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, rfl⟩))).1,
          rfl, by simp [trans, affPerm]⟩
    | some u =>
      cases z₂ with
      | none =>
        refine ⟨fracPerm u 1 0 one_ne_zero,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨u, 1, 0, one_ne_zero, rfl⟩⟩,
          rfl, by simp [fracPerm]⟩
      | some y =>
        have huv : y - u ≠ 0 := by
          intro h0
          apply hne
          rw [sub_eq_zero.mp h0]
        refine ⟨fracPerm u (y - u) 1 huv,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨u, y - u, 1, huv, rfl⟩⟩,
          rfl, by simp [fracPerm]⟩
  have hDT : IsDoublyTransitive G := by
    intro x₁ x₂ y₁ y₂ hx hy
    rcases hpair_map x₁ x₂ hx with ⟨g₁, hg₁, hx₁, hx₂⟩
    rcases hpair_map y₁ y₂ hy with ⟨g₂, hg₂, hy₁, hy₂⟩
    refine ⟨g₂ * g₁⁻¹, G.mul_mem _ _ hg₂ (G.inv_mem _ hg₁), ?_, ?_⟩
    · rw [Equiv.Perm.mul_apply, ← hx₁, ← Equiv.Perm.mul_apply g₁⁻¹ g₁, inv_mul_cancel,
        Equiv.Perm.one_apply, hy₁]
    · rw [Equiv.Perm.mul_apply, ← hx₂, ← Equiv.Perm.mul_apply g₁⁻¹ g₁, inv_mul_cancel,
        Equiv.Perm.one_apply, hy₂]
  have htwo_ne : (1 : K) + 1 ≠ 0 := by
    intro h2
    have hK_even : Fintype.card K % 2 = 0 := by
      have hinv : ∀ x : K, (x + 1) + 1 = x := by
        intro x
        rw [add_assoc, h2, add_zero]
      have hfp : ∀ x : K, x + 1 ≠ x := by
        intro x hx
        exact one_ne_zero (by linear_combination hx)
      have := even_card_of_fp_free_involution (fun x : K => x + 1) hinv _ Finset.univ rfl
        (fun a _ => Finset.mem_univ _) (fun a _ => hfp a)
      simpa using this
    omega
  let t : Equiv.Perm (Option K) := affPerm (-1) 0 (neg_ne_zero.mpr one_ne_zero)
  have ht_stab : t ∈ pointStab G none := by
    rw [mem_pointStab]
    exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨-1, 0, _, rfl⟩⟩, rfl⟩
  have ht1 : t ≠ 1 := by
    intro ht
    have := congrArg (fun p => p (some 1)) ht
    simp only [t, affPerm, Equiv.coe_fn_mk, Equiv.Perm.one_apply, Option.some.injEq] at this
    apply htwo_ne
    linear_combination -this
  have ht2 : t * t = 1 := by
    apply Equiv.Perm.ext
    intro z
    cases z <;> simp [t, affPerm, Equiv.Perm.mul_apply]
  have hfix : fixSet t = {none, some 0} := by
    ext z
    simp only [fixSet, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    cases z with
    | none => simp [t, affPerm]
    | some x =>
      simp only [t, affPerm, Equiv.coe_fn_mk, Option.some.injEq, reduceCtorEq, false_or]
      constructor
      · intro hx
        have hmul : ((1 : K) + 1) * x = 0 := by linear_combination -hx
        exact (mul_eq_zero.mp hmul).resolve_left htwo_ne
      · rintro rfl
        ring
  have hfix_card : (fixSet t).card = 2 := by
    rw [hfix, Finset.card_pair (by simp)]
  exact ⟨G, N, Fintype.card_option, hN_card, hDT, hN_abnorm, hN_reg, t, ht_stab, ht1, ht2, hfix_card⟩

end OMA.P_mo_470826

theorem OMA.solution : type_of% @OMA.S_mo_470826.main := by
  refine ⟨?_, OMA.P_mo_470826.part4_realization⟩
  intro X _ _ G x N hcard3 hDT hN hsemi
  refine ⟨⟨OMA.P_mo_470826.part1_dvd hN hsemi,
    OMA.P_mo_470826.part1_odd hcard3 hN hsemi,
    fun g _ hgx => OMA.P_mo_470826.part1_ti hN hsemi hgx,
    OMA.P_mo_470826.part1_card_bound hcard3 hDT hN hsemi⟩,
    ?_, ?_⟩
  · intro hreg
    refine ⟨fun y hy => ⟨OMA.P_mo_470826.part2_card_stab hN hreg hy,
        OMA.P_mo_470826.part2_inter hN hreg.1 hy,
        fun g hg => OMA.P_mo_470826.part2_fixSet_card hN hreg hy hg⟩,
      fun g hg hcent => OMA.P_mo_470826.part2_centralizer hcard3 hN hreg hg hcent⟩
  · intro heven
    refine ⟨fun t _ ht1 ht2 => OMA.P_mo_470826.part3_even_and_not_mem hcard3 hN hsemi heven ht1 ht2,
      fun hreg t ht ht1 ht2 hle =>
        OMA.P_mo_470826.part3_involution_inverts hcard3 hN hreg heven ht ht1 ht2 hle⟩
