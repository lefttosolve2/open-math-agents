import OMAStatements.S_mo_492780

open OMA.S_mo_492780

theorem g_h3 {K : Type*} [Group K] (a b : K) (h1 : a*b*a = b*a*b) (h2 : b*a*a*b = a) :
    a*b*b*a = b := by
  have hDa : (a*b*a)*a = b*(a*b*a) := by
    calc (a*b*a)*a = (b*a*b)*a := by rw [h1]
      _ = b*(a*b*a) := by group
  have hDb : (a*b*a)*b = a*(a*b*a) := by
    calc (a*b*a)*b = a*(b*a*b) := by group
      _ = a*(a*b*a) := by rw [h1]
  have key : (a*b*a)*(b*a*a*b) = (a*b*b*a)*(a*b*a) := by
    calc (a*b*a)*(b*a*a*b) = ((a*b*a)*b)*a*a*b := by group
      _ = (a*(a*b*a))*a*a*b := by rw [hDb]
      _ = a*((a*b*a)*a)*a*b := by group
      _ = a*(b*(a*b*a))*a*b := by rw [hDa]
      _ = a*b*((a*b*a)*a)*b := by group
      _ = a*b*(b*(a*b*a))*b := by rw [hDa]
      _ = a*b*b*((a*b*a)*b) := by group
      _ = a*b*b*(a*(a*b*a)) := by rw [hDb]
      _ = (a*b*b*a)*(a*b*a) := by group
  have h' : (a*b*a)*(b*a*a*b) = b*(a*b*a) := by rw [h2]; exact hDa
  rw [h'] at key
  exact mul_right_cancel key.symm

theorem g_d1 {K : Type*} [Group K] (a b : K) (h1 : a*b*a = b*a*b) (h2 : b*a*a*b = a)
    (h3 : a*b*b*a = b) : b*b*b = a*a*a := by
  calc b*b*b = b*(a*b*b*a)*b := by rw [h3]
    _ = (b*a*b)*(b*a*b) := by group
    _ = (a*b*a)*(a*b*a) := by rw [← h1]
    _ = a*(b*a*a*b)*a := by group
    _ = a*a*a := by rw [h2]

theorem g_d2 {K : Type*} [Group K] (a b : K) (d1 : b*b*b = a*a*a) :
    b*a*a*a = a*a*a*b := by
  calc b*a*a*a = b*(b*b*b) := by rw [d1]; group
    _ = (b*b*b)*b := by group
    _ = a*a*a*b := by rw [d1]

theorem g_6a {K : Type*} [Group K] (a b : K) (h1 : a*b*a = b*a*b) (h2 : b*a*a*b = a)
    (h3 : a*b*b*a = b) : a*a*a*a*a*a = 1 := by
  have d1 := g_d1 a b h1 h2 h3
  have hX : (a*b*b*a)*(b*a*a*b) = b*a := by rw [h3, h2]
  have hY : (a*b*b*a)*(b*a*a*b) = (a*a*a*a*a*a)*(b*a) := by
    calc (a*b*b*a)*(b*a*a*b) = a*b*b*(a*b*a)*a*b := by group
      _ = a*b*b*(b*a*b)*a*b := by rw [h1]
      _ = a*(b*b*b)*a*b*a*b := by group
      _ = a*(a*a*a)*a*b*a*b := by rw [d1]
      _ = a*a*a*a*a*(b*a*b) := by group
      _ = a*a*a*a*a*(a*b*a) := by rw [← h1]
      _ = (a*a*a*a*a*a)*(b*a) := by group
  have h : (a*a*a*a*a*a)*(b*a) = 1*(b*a) := (hY.symm.trans hX).trans (one_mul _).symm
  exact mul_right_cancel h

theorem g_d3 {K : Type*} [Group K] (a b : K) (h3 : a*b*b*a = b) (h6 : a*a*a*a*a*a = 1) :
    a*a*a*a*a*b = b*b*a := by
  calc a*a*a*a*a*b = a*a*a*a*a*(a*b*b*a) := by rw [h3]
    _ = (a*a*a*a*a*a)*b*b*a := by group
    _ = b*b*a := by rw [h6]; group

theorem g_d4 {K : Type*} [Group K] (a b : K) (h2 : b*a*a*b = a) (h6b : b*b*b*b*b*b = 1)
    (d1 : b*b*b = a*a*a) (d2 : b*a*a*a = a*a*a*b) : a*a*a*a*b*b = b*a*a := by
  have d2' : b*(a*a*a) = a*a*a*b := by simpa only [mul_assoc] using d2
  symm
  calc b*a*a = b*a*a*(b*b*b*b*b*b) := by rw [h6b, mul_one]
    _ = (b*a*a*b)*b*b*b*b*b := by group
    _ = a*b*b*b*b*b := by rw [h2]
    _ = a*b*b*(b*b*b) := by group
    _ = a*b*b*(a*a*a) := by rw [d1]
    _ = a*(b*(b*(a*a*a))) := by group
    _ = a*(b*(a*a*a*b)) := by rw [d2']
    _ = a*((b*(a*a*a))*b) := by group
    _ = a*((a*a*a*b)*b) := by rw [d2']
    _ = a*a*a*a*b*b := by group

theorem g_d5 {K : Type*} [Group K] (a b : K) (h1 : a*b*a = b*a*b) (h3 : a*b*b*a = b) :
    a*a*b*a*a = b*b := by
  calc a*a*b*a*a = a*(a*b*a)*a := by group
    _ = a*(b*a*b)*a := by rw [h1]
    _ = (a*b*a)*(b*a) := by group
    _ = (b*a*b)*(b*a) := by rw [h1]
    _ = b*(a*b*b*a) := by group
    _ = b*b := by rw [h3]


def PP {K : Type*} [Group K] (a b g : K) : Prop :=
  g = 1 ∨
  g = a ∨
  g = b ∨
  g = a*(a) ∨
  g = a*(b) ∨
  g = b*(a) ∨
  g = b*(b) ∨
  g = a*(a*(a)) ∨
  g = a*(a*(b)) ∨
  g = a*(b*(a)) ∨
  g = a*(b*(b)) ∨
  g = b*(a*(a)) ∨
  g = b*(b*(a)) ∨
  g = a*(a*(a*(a))) ∨
  g = a*(a*(a*(b))) ∨
  g = a*(a*(b*(a))) ∨
  g = a*(a*(b*(b))) ∨
  g = a*(b*(a*(a))) ∨
  g = b*(b*(a*(a))) ∨
  g = a*(a*(a*(a*(a)))) ∨
  g = a*(a*(a*(a*(b)))) ∨
  g = a*(a*(a*(b*(a)))) ∨
  g = a*(a*(a*(b*(b)))) ∨
  g = a*(a*(a*(a*(b*(a)))))
theorem closure_step {K : Type*} [Group K] (a b : K) (R1 : b*a*b = a*b*a) (R2 : b*a*a*b = a) (R3 : a*b*b*a = b) (R4 : a*a*a*a*a*a = 1) (R5 : a*a*b*a*a = b*b) (R6 : b*a*a*a = a*a*a*b) (R7 : a*a*a*a*a*b = b*b*a) (R8 : a*a*a*a*b*b = b*a*a) (R9 : b*b*b = a*a*a)
    (g : K) (hg : PP a b g) : PP a b (g * a) ∧ PP a b (g * b) := by
  have R1p : b*(a*(b)) = a*(b*(a)) := by simpa only [mul_assoc] using R1
  have R1t : ∀ t : K, b*(a*(b*(t))) = a*(b*(a*(t))) := fun t => by
    simpa only [mul_assoc, one_mul] using congrArg (fun z => z * t) R1
  have R2p : b*(a*(a*(b))) = a := by simpa only [mul_assoc] using R2
  have R2t : ∀ t : K, b*(a*(a*(b*(t)))) = a*(t) := fun t => by
    simpa only [mul_assoc, one_mul] using congrArg (fun z => z * t) R2
  have R3p : a*(b*(b*(a))) = b := by simpa only [mul_assoc] using R3
  have R3t : ∀ t : K, a*(b*(b*(a*(t)))) = b*(t) := fun t => by
    simpa only [mul_assoc, one_mul] using congrArg (fun z => z * t) R3
  have R4p : a*(a*(a*(a*(a*(a))))) = 1 := by simpa only [mul_assoc] using R4
  have R4t : ∀ t : K, a*(a*(a*(a*(a*(a*(t)))))) = t := fun t => by
    simpa only [mul_assoc, one_mul] using congrArg (fun z => z * t) R4
  have R5p : a*(a*(b*(a*(a)))) = b*(b) := by simpa only [mul_assoc] using R5
  have R5t : ∀ t : K, a*(a*(b*(a*(a*(t))))) = b*(b*(t)) := fun t => by
    simpa only [mul_assoc, one_mul] using congrArg (fun z => z * t) R5
  have R6p : b*(a*(a*(a))) = a*(a*(a*(b))) := by simpa only [mul_assoc] using R6
  have R6t : ∀ t : K, b*(a*(a*(a*(t)))) = a*(a*(a*(b*(t)))) := fun t => by
    simpa only [mul_assoc, one_mul] using congrArg (fun z => z * t) R6
  have R7p : a*(a*(a*(a*(a*(b))))) = b*(b*(a)) := by simpa only [mul_assoc] using R7
  have R7t : ∀ t : K, a*(a*(a*(a*(a*(b*(t)))))) = b*(b*(a*(t))) := fun t => by
    simpa only [mul_assoc, one_mul] using congrArg (fun z => z * t) R7
  have R8p : a*(a*(a*(a*(b*(b))))) = b*(a*(a)) := by simpa only [mul_assoc] using R8
  have R8t : ∀ t : K, a*(a*(a*(a*(b*(b*(t)))))) = b*(a*(a*(t))) := fun t => by
    simpa only [mul_assoc, one_mul] using congrArg (fun z => z * t) R8
  have R9p : b*(b*(b)) = a*(a*(a)) := by simpa only [mul_assoc] using R9
  have R9t : ∀ t : K, b*(b*(b*(t))) = a*(a*(a*(t))) := fun t => by
    simpa only [mul_assoc, one_mul] using congrArg (fun z => z * t) R9
  unfold PP at hg ⊢
  rcases hg with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> constructor <;> (try simp only [one_mul]) <;> (try simp only [mul_assoc]) <;> (try simp only [*]) <;> simp

theorem g_6b {K : Type*} [Group K] (a b : K) (d1 : b*b*b = a*a*a) (h6 : a*a*a*a*a*a = 1) :
    b*b*b*b*b*b = 1 := by
  calc b*b*b*b*b*b = (b*b*b)*(b*b*b) := by group
    _ = (a*a*a)*(a*a*a) := by rw [d1]
    _ = a*a*a*a*a*a := by group
    _ = 1 := h6

theorem rel_braid (i j : Fin 3) :
    (PresentedGroup.of i * PresentedGroup.of j * PresentedGroup.of i : G) =
      PresentedGroup.of j * PresentedGroup.of i * PresentedGroup.of j := by
  have h := PresentedGroup.one_of_mem (rels := relations)
    (x := FreeGroup.of i * FreeGroup.of j * FreeGroup.of i *
      (FreeGroup.of j * FreeGroup.of i * FreeGroup.of j)⁻¹) (Or.inl ⟨i, j, rfl⟩)
  simp only [map_mul, map_inv] at h
  exact mul_inv_eq_one.mp h

theorem rel_abc : (PresentedGroup.of 0 * PresentedGroup.of 1 * PresentedGroup.of 2 : G) = 1 := by
  have h := PresentedGroup.one_of_mem (rels := relations)
    (x := FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 2) (Or.inr rfl)
  simp only [map_mul] at h
  exact h

abbrev gA : G := PresentedGroup.of 0
abbrev gB : G := PresentedGroup.of 1
abbrev gC : G := PresentedGroup.of 2

theorem hC_eq : gC = gB⁻¹ * gA⁻¹ := by
  rw [← mul_inv_rev]
  exact eq_inv_of_mul_eq_one_right rel_abc

theorem h1_G : gA * gB * gA = gB * gA * gB := rel_braid 0 1

theorem g_h2 {K : Type*} [Group K] (a b c : K) (hC : c = b⁻¹ * a⁻¹) (hbc : b * c * b = c * b * c) :
    b * a * a * b = a := by
  have key : a⁻¹ * (b * a * a * b) = 1 := by
    calc a⁻¹ * (b * a * a * b) = (b * c * b) * (c * b * c)⁻¹ := by
          rw [hC]; group; simp only [zpow_two, mul_assoc]
      _ = 1 := by rw [hbc]; exact mul_inv_cancel _
  exact (inv_mul_eq_one.mp key).symm

theorem h2_G : gB * gA * gA * gB = gA := g_h2 gA gB gC hC_eq (rel_braid 1 2)

theorem h3_G : gA * gB * gB * gA = gB := g_h3 gA gB h1_G h2_G

def wl : List G := [1, gA, gB, gA*(gA), gA*(gB), gB*(gA), gB*(gB), gA*(gA*(gA)), gA*(gA*(gB)), gA*(gB*(gA)), gA*(gB*(gB)), gB*(gA*(gA)), gB*(gB*(gA)), gA*(gA*(gA*(gA))), gA*(gA*(gA*(gB))), gA*(gA*(gB*(gA))), gA*(gA*(gB*(gB))), gA*(gB*(gA*(gA))), gB*(gB*(gA*(gA))), gA*(gA*(gA*(gA*(gA)))), gA*(gA*(gA*(gA*(gB)))), gA*(gA*(gA*(gB*(gA)))), gA*(gA*(gA*(gB*(gB)))), gA*(gA*(gA*(gA*(gB*(gA)))))]

theorem step_G (g : G) (hg : PP gA gB g) : PP gA gB (g * gA) ∧ PP gA gB (g * gB) := by
  have d1 := g_d1 gA gB h1_G h2_G h3_G
  have h6 := g_6a gA gB h1_G h2_G h3_G
  have h6b := g_6b gA gB d1 h6
  have d2 := g_d2 gA gB d1
  exact closure_step gA gB h1_G.symm h2_G h3_G h6 (g_d5 gA gB h1_G h3_G) d2
    (g_d3 gA gB h3_G h6) (g_d4 gA gB h2_G h6b d1 d2) d1 g hg

theorem all_PP (g : G) : PP gA gB g := by
  have d1 := g_d1 gA gB h1_G h2_G h3_G
  have h6 := g_6a gA gB h1_G h2_G h3_G
  have h6b := g_6b gA gB d1 h6
  let M : Submonoid G := Submonoid.closure ({gA, gB} : Set G)
  have hAM : gA ∈ M := Submonoid.subset_closure (by simp)
  have hBM : gB ∈ M := Submonoid.subset_closure (by simp)
  have hpow : ∀ x : G, x ∈ M → x * x * x * x * x * x = 1 → x⁻¹ ∈ M := by
    intro x hx h
    have : x⁻¹ = x * (x * (x * (x * x))) := by
      apply inv_eq_of_mul_eq_one_right
      calc x * (x * (x * (x * (x * x)))) = x * x * x * x * x * x := by group
        _ = 1 := h
    rw [this]
    exact M.mul_mem hx (M.mul_mem hx (M.mul_mem hx (M.mul_mem hx hx)))
  have hAi : gA⁻¹ ∈ M := hpow gA hAM h6
  have hBi : gB⁻¹ ∈ M := hpow gB hBM h6b
  let H : Subgroup G :=
    { carrier := {x | x ∈ M ∧ x⁻¹ ∈ M}
      mul_mem' := fun {x y} hx hy =>
        ⟨M.mul_mem hx.1 hy.1, by rw [mul_inv_rev]; exact M.mul_mem hy.2 hx.2⟩
      one_mem' := ⟨M.one_mem, by rw [inv_one]; exact M.one_mem⟩
      inv_mem' := fun {x} hx => ⟨hx.2, by rw [inv_inv]; exact hx.1⟩ }
  have hgen : ∀ j : Fin 3, (PresentedGroup.of j : G) ∈ H := by
    intro j
    fin_cases j
    · exact ⟨hAM, hAi⟩
    · exact ⟨hBM, hBi⟩
    · refine ⟨?_, ?_⟩
      · show gC ∈ M
        rw [hC_eq]; exact M.mul_mem hBi hAi
      · show gC⁻¹ ∈ M
        rw [hC_eq, mul_inv_rev, inv_inv, inv_inv]; exact M.mul_mem hAM hBM
  have hM : ∀ x : G, x ∈ M := fun x => (PresentedGroup.generated_by relations H hgen x).1
  have hP : ∀ x : G, x ∈ M → ∀ s : G, PP gA gB s → PP gA gB (s * x) := by
    intro x hx
    induction hx using Submonoid.closure_induction with
    | mem x hx =>
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact fun s hs => (step_G s hs).1
      · exact fun s hs => (step_G s hs).2
    | one => exact fun s hs => by rwa [mul_one]
    | mul x y _ _ ihx ihy => exact fun s hs => by rw [← mul_assoc]; exact ihy _ (ihx s hs)
  have h := hP g (hM g) 1 (Or.inl rfl)
  rwa [one_mul] at h

theorem mem_wl (g : G) : g ∈ wl := by
  have := all_PP g
  unfold PP at this
  simp only [wl, List.mem_cons, List.mem_nil_iff, or_false]
  exact this

def mkP (f g : Fin 8 → Fin 8) (h1 : ∀ x, g (f x) = x) (h2 : ∀ x, f (g x) = x) :
    Equiv.Perm (Fin 8) := ⟨f, g, h1, h2⟩

def sa : Equiv.Perm (Fin 8) :=
  mkP ![7, 3, 5, 4, 0, 2, 1, 6] ![4, 6, 5, 1, 3, 2, 7, 0] (by decide) (by decide)
def sb : Equiv.Perm (Fin 8) :=
  mkP ![1, 0, 6, 5, 7, 4, 3, 2] ![1, 0, 7, 6, 5, 3, 2, 4] (by decide) (by decide)
def sc : Equiv.Perm (Fin 8) :=
  mkP ![5, 2, 3, 0, 6, 7, 4, 1] ![3, 7, 1, 2, 6, 0, 4, 5] (by decide) (by decide)

def phi : G →* Equiv.Perm (Fin 8) :=
  PresentedGroup.toGroup (f := ![sa, sb, sc]) (by
    intro r hr
    rcases hr with ⟨i, j, rfl⟩ | rfl
    · simp only [map_mul, map_inv, FreeGroup.lift_apply_of]
      rw [mul_inv_eq_one]
      fin_cases i <;> fin_cases j <;> decide
    · simp only [map_mul, FreeGroup.lift_apply_of]
      decide)

theorem phi_A : phi gA = sa := PresentedGroup.toGroup.of _
theorem phi_B : phi gB = sb := PresentedGroup.toGroup.of _

set_option maxRecDepth 100000 in
theorem wl_nodup : wl.Nodup := by
  have h : (wl.map phi).Nodup := by
    simp only [wl, List.map_cons, List.map_nil, map_mul, map_one, phi_A, phi_B]
    decide
  exact List.Nodup.of_map phi h

theorem card_G : Nat.card G = 24 := by
  classical
  have hfin : (Set.univ : Set G).Finite :=
    (wl.toFinset.finite_toSet).subset (fun g _ => by
      rw [Finset.mem_coe, List.mem_toFinset]; exact mem_wl g)
  apply le_antisymm
  · rw [← Set.ncard_univ]
    calc Set.ncard (Set.univ : Set G) ≤ Set.ncard (wl.toFinset : Set G) :=
          Set.ncard_le_ncard (fun g _ => by
            rw [Finset.mem_coe, List.mem_toFinset]; exact mem_wl g) (Finset.finite_toSet _)
      _ = wl.toFinset.card := Set.ncard_coe_finset _
      _ ≤ wl.length := List.toFinset_card_le wl
      _ = 24 := by simp [wl]
  · rw [← Set.ncard_univ]
    calc 24 = wl.length := by simp [wl]
      _ = wl.toFinset.card := (List.toFinset_card_of_nodup wl_nodup).symm
      _ = Set.ncard (wl.toFinset : Set G) := (Set.ncard_coe_finset _).symm
      _ ≤ Set.ncard (Set.univ : Set G) := Set.ncard_le_ncard (Set.subset_univ _) hfin

theorem g_word {K : Type*} [Group K] (a b c : K) (hC : c = b⁻¹ * a⁻¹) (h3 : a * b * b * a = b) :
    c * b * b * c * (c * a) = 1 := by
  have h3' : a⁻¹ * b * a⁻¹ = b * b := by
    calc a⁻¹ * b * a⁻¹ = a⁻¹ * (a * b * b * a) * a⁻¹ := by rw [h3]
      _ = b * b := by group
  rw [hC]
  calc b⁻¹ * a⁻¹ * b * b * (b⁻¹ * a⁻¹) * (b⁻¹ * a⁻¹ * a) = b⁻¹ * (a⁻¹ * b * a⁻¹) * b⁻¹ := by group
    _ = 1 := by rw [h3']; group

theorem word_trivial : gC * gB * gB * gC * (gC * gA) = 1 := g_word gA gB gC hC_eq h3_G

theorem OMA.solution : type_of% @OMA.S_mo_492780.main := ⟨card_G, word_trivial⟩
