import OMAStatements.S_mo_376344

namespace ZetaAux376344

open Finsupp Set
open OMA.S_mo_376344
universe u

lemma boundary_single {G : Type u} [Group G] (n : ℕ) (w : Fin (n + 1) → G) (m : ℤ) :
    barBoundary G n (single w m) = single (fun i => w i.succ) m +
      ∑ j : Fin (n + 1), (-1 : ℤ) ^ ((j : ℕ) + 1) • single (Fin.contractNth j (· * ·) w) m := by
  simp [barBoundary]

lemma boundary₂ {G : Type u} [Group G] (a b : G) (m : ℤ) :
    barBoundary G 1 (single ![a, b] m) =
      single ![b] m - single ![a * b] m + single ![a] m := by
  let w : Fin 2 → G := ![a, b]
  have htail : (fun i : Fin 1 => w i.succ) = ![b] := by funext i; fin_cases i; rfl
  have h₀ : Fin.contractNth 0 (· * ·) w = ![a * b] := by funext i; fin_cases i; rfl
  have h₁ : Fin.contractNth 1 (· * ·) w = ![a] := by funext i; fin_cases i; rfl
  change barBoundary G 1 (single w m) = _
  rw [boundary_single, htail, Fin.sum_univ_two, h₀, h₁]
  norm_num
  abel

lemma boundary₃ {G : Type u} [Group G] (w : Fin 3 → G) (m : ℤ) :
    barBoundary G 2 (single w m) =
      single ![w 1, w 2] m - single ![w 0 * w 1, w 2] m +
      single ![w 0, w 1 * w 2] m - single ![w 0, w 1] m := by
  have htail : (fun i : Fin 2 => w i.succ) = ![w 1, w 2] := by funext i; fin_cases i <;> rfl
  have h₀ : Fin.contractNth 0 (· * ·) w = ![w 0 * w 1, w 2] := by
    funext i; fin_cases i <;> rfl
  have h₁ : Fin.contractNth 1 (· * ·) w = ![w 0, w 1 * w 2] := by
    funext i; fin_cases i <;> rfl
  have h₂ : Fin.contractNth 2 (· * ·) w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
  rw [boundary_single, htail, Fin.sum_univ_three, h₀, h₁, h₂]
  norm_num
  abel

structure Block : Type u where
  x : ℤ
  y : ℤ
  z : ℤ
  u : ℤ
  v : ℤ

def blockMul (a b : Block) : Block :=
  ⟨a.x + b.x, a.y + b.y, a.z + b.z, a.u + b.u + a.x * b.y, a.v + b.v + a.y * b.z⟩

def blockInv (a : Block) : Block :=
  ⟨-a.x, -a.y, -a.z, -a.u + a.x * a.y, -a.v + a.y * a.z⟩

instance : Mul Block := ⟨blockMul⟩
instance : One Block := ⟨⟨0, 0, 0, 0, 0⟩⟩
instance : Inv Block := ⟨blockInv⟩

lemma mul_blocks (a b : Block) : a * b = blockMul a b := rfl
lemma inv_block (a : Block) : a⁻¹ = blockInv a := rfl
lemma one_block : (1 : Block) = ⟨0, 0, 0, 0, 0⟩ := rfl

instance : Group Block := Group.ofLeftAxioms
  (fun a b c => by
    simp only [mul_blocks, blockMul]
    congr 1 <;> ring)
  (fun a => by cases a; simp [mul_blocks, one_block, blockMul])
  (fun a => by
    simp only [mul_blocks, inv_block, one_block, blockInv, blockMul]
    congr 1 <;> ring)

def K : Subgroup Block where
  carrier := {a | a.x = 0 ∧ a.y = 0 ∧ a.z = 0 ∧ a.v = 0}
  one_mem' := ⟨rfl, rfl, rfl, rfl⟩
  mul_mem' := by
    rintro a b ⟨ha, ha', ha'', ha'''⟩ ⟨hb, hb', hb'', hb'''⟩
    simp [mul_blocks, blockMul, ha, ha', ha'', ha''', hb, hb', hb'', hb''']
  inv_mem' := by
    rintro a ⟨ha, ha', ha'', ha'''⟩
    simp [inv_block, blockInv, ha, ha', ha'', ha''']

def a : Block := ⟨1, 0, 0, 0, 0⟩
def b : Block := ⟨0, 1, 0, 0, 0⟩
def g : Block := ⟨0, 0, 1, 0, 0⟩
def k : Block := ⟨0, 0, 0, 1, 0⟩

lemma centralizes (t : Block) (ht : t ∈ K) : g * t = t * g := by
  obtain ⟨hx, hy, hz, hv⟩ := ht
  simp only [mul_blocks, g, blockMul]
  congr 1 <;> simp [hx, hy, hz, hv]

def cocycle (a b : Block) : ℤ := a.x * b.v + a.u * b.z

lemma cocycle_identity (a b c : Block) :
    cocycle b c - cocycle (a * b) c + cocycle a (b * c) - cocycle a b = 0 := by
  simp only [mul_blocks, blockMul, cocycle]
  ring

noncomputable def detect : Chains Block 2 →ₗ[ℤ] ℤ :=
  lsum ℤ fun w => LinearMap.smulRight LinearMap.id (cocycle (w 0) (w 1))

lemma detect_single (a b : Block) (m : ℤ) :
    detect (single ![a, b] m) = m * cocycle a b := by
  simp [detect]

lemma detect_boundary (t : Chains Block 3) : detect (barBoundary Block 2 t) = 0 := by
  have h : detect.comp (barBoundary Block 2) = 0 := by
    apply Finsupp.lhom_ext
    intro w m
    simp only [LinearMap.comp_apply, boundary₃, map_sub, map_add, detect_single,
      LinearMap.zero_apply]
    linear_combination m * cocycle_identity (w 0) (w 1) (w 2)
  exact LinearMap.congr_fun h t

lemma detect_subgroup {t : Chains Block 2} (ht : t ∈ subgroupChains K 2) : detect t = 0 := by
  have h : subgroupChains K 2 ≤ detect.ker := by
    rw [subgroupChains, Finsupp.supported_eq_span_single]
    apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    have he : w = ![w 0, w 1] := by funext i; fin_cases i <;> rfl
    have hw₀ : w 0 ∈ K := hw 0
    have hw₁ : w 1 ∈ K := hw 1
    obtain ⟨hx, _, _, _⟩ := hw₀
    obtain ⟨_, _, hz, hv⟩ := hw₁
    change detect (single w 1) = 0
    rw [he, detect_single]
    simp [cocycle, hx, hz, hv]
  exact h ht

noncomputable def cycle : Chains Block 2 :=
  single ![k, b * a] 1 - single ![a, b] 1 + single ![b, a] 1

lemma isRelativeCycle : barBoundary Block.{u} 1 cycle ∈ subgroupChains K 1 := by
  have hmul : k.{u} * (b * a) = a * b := rfl
  have he : barBoundary Block.{u} 1 cycle = single ![k] 1 := by
    simp only [cycle, map_add, map_sub, boundary₂, hmul]
    abel
  rw [he]
  apply Finsupp.single_mem_supported
  intro i
  fin_cases i
  exact ⟨rfl, rfl, rfl, rfl⟩

lemma conj_single (a b : Block) (m : ℤ) : conjugation g 2 (single ![a, b] m) =
    single ![g * a * g⁻¹, g * b * g⁻¹] m := by
  rw [conjugation, lmapDomain_apply, mapDomain_single]
  congr 1
  funext i
  fin_cases i <;> rfl

lemma detects_difference : detect (conjugation g 2 cycle - cycle) = 1 := by
  simp only [cycle, map_add, map_sub, conj_single, detect_single]
  decide

end ZetaAux376344

open OMA.S_mo_376344 ZetaAux376344

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_376344.main) := by
  intro h
  have hm := (h Block K g centralizes).2 1 cycle isRelativeCycle
  obtain ⟨p, ⟨q, rfl⟩, t, ht, he⟩ := Submodule.mem_sup.mp hm
  have hd : detect (conjugation g 2 cycle - cycle) = 0 := by
    rw [← he, map_add, detect_boundary, detect_subgroup ht, add_zero]
  rw [detects_difference] at hd
  exact one_ne_zero hd
