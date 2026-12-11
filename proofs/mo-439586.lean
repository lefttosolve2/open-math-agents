import OMAStatements.S_mo_439586
import Mathlib

/-!
Since the chart is injective, sector inclusion is inclusion of open orthants, which is the
coordinatewise order (test with the point `w + (v i - w i) / 2`). A fixer of some sector of
direction `v'` also fixes the smaller sector with corner `max v v'`. Finally, writing
`g = p * n * b` with `b` fixing the sector of corner `v'`, the subsector of `g • sector v0`
with corner `max v0 v'` lies in the apartment `p • A`, which contains `Ω` as `p` fixes `Ω`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_439586.main := by
  intro G ι X _ _ _ chart N Ω hinj _ hΩ hN
  have key : ∀ v w : ι → ℝ, (∀ i, v i ≤ w i) →
      OMA.S_mo_439586.sector chart w ⊆ OMA.S_mo_439586.sector chart v := by
    intro v w h
    rintro _ ⟨x, hx, rfl⟩
    have hx' : ∀ i, v i < x i := fun i => lt_of_le_of_lt (h i) (hx i)
    exact ⟨x, hx', rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro v w
    refine ⟨?_, key v w⟩
    intro hsub i
    by_contra hlt
    rw [not_le] at hlt
    have hx : ∀ j, w j < w j + (v i - w i) / 2 := fun j => by linarith
    have hmem : chart (fun j => w j + (v i - w i) / 2) ∈ OMA.S_mo_439586.sector chart w :=
      ⟨_, hx, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hsub hmem
    have hy' := hinj hyx
    have h1 : v i < y i := hy i
    have h2 : y i = w i + (v i - w i) / 2 := congrFun hy' i
    linarith
  · intro v b
    constructor
    · intro hb
      obtain ⟨v', hv'⟩ := Set.mem_iUnion.mp hb
      refine ⟨fun i => max (v i) (v' i), key v _ (fun i => le_max_left _ _), ?_⟩
      change ∀ x ∈ OMA.S_mo_439586.sector chart (fun i => max (v i) (v' i)), b • x = x
      intro x hx
      exact hv' x (key v' _ (fun i => le_max_right _ _) hx)
    · rintro ⟨w, -, hw⟩
      exact Set.mem_iUnion.mpr ⟨w, hw⟩
  · intro hdec C hC
    obtain ⟨⟨g, v0⟩, rfl⟩ := hC
    obtain ⟨p, hp, n, hn, b, hb, rfl⟩ := hdec g
    obtain ⟨v', hv'⟩ := Set.mem_iUnion.mp hb
    have hA : OMA.S_mo_439586.translate p (Set.range chart) ∈
        OMA.S_mo_439586.apartments (G := G) chart :=
      Set.mem_range_self (f := fun g : G => OMA.S_mo_439586.translate g (Set.range chart)) p
    have hS : OMA.S_mo_439586.translate (p * n * b)
        (OMA.S_mo_439586.sector chart (fun i => max (v0 i) (v' i))) ∈
        OMA.S_mo_439586.sectors (G := G) chart :=
      Set.mem_range_self
        (f := fun q : G × (ι → ℝ) =>
          OMA.S_mo_439586.translate q.1 (OMA.S_mo_439586.sector chart q.2))
        (p * n * b, fun i => max (v0 i) (v' i))
    refine ⟨_, hA, ?_, _, hS, ?_, ?_⟩
    · intro x hx
      exact ⟨x, hΩ hx, hp x hx⟩
    · rintro _ ⟨x, hx, rfl⟩
      exact ⟨x, key v0 _ (fun i => le_max_left _ _) hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩
      have hbx : b • x = x := hv' x (key v' _ (fun i => le_max_right _ _) hx)
      have hxr : x ∈ Set.range chart := by
        obtain ⟨y, -, hy⟩ := hx
        exact ⟨y, hy⟩
      have hnx : n • x ∈ Set.range chart := by
        rw [← hN n hn]
        exact ⟨x, hxr, rfl⟩
      refine ⟨n • x, hnx, ?_⟩
      change p • n • x = (p * n * b) • x
      rw [mul_smul, mul_smul, hbx]
