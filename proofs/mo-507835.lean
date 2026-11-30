import OMAStatements.S_mo_507835
import Mathlib.Tactic

-- Problem: A conjecture related to Erdős Problem 86
-- Upstream: formal-conjectures statements/mo-507835.lean:0 (declaration OMA.S_mo_507835.main)

namespace OMA.Mo507835

open OMA.S_mo_507835

abbrev Residue := Fin 32

def bits (r : Residue) : BitVec 5 := BitVec.ofFin r

def translate (s r : Residue) : Residue := (bits s ^^^ bits r).toFin

def toggle (r : Residue) (i : Fin 6) : Residue :=
  (bits r ^^^ BitVec.twoPow 5 i).toFin

-- Row r lists the chosen directions as set bits, for the first five coordinate parities r.
def minusMasks : Array ℕ :=
  #[31,43,58,27,43,15,31,45,31,43,59,59,43,15,31,45,
    45,31,15,43,27,58,43,31,45,31,15,59,27,58,43,31]

def plusMasks : Array ℕ :=
  #[60,55,54,49,55,46,60,53,60,53,54,25,55,46,60,53,
    53,60,46,55,57,54,55,60,53,60,46,39,57,54,55,60]

def selected (masks : Array ℕ) (r : Residue) (i : Fin 6) : Bool :=
  (masks[r.val]?.getD 0).testBit i.val

def directions (masks : Array ℕ) (r : Residue) : Finset (Fin 6) :=
  Finset.univ.filter fun i => selected masks r i

private theorem certificate (r : Residue) (i j : Fin 6) (hij : i ≠ j) :
    ¬ (selected minusMasks r i = true ∧ selected minusMasks r j = true ∧
      selected plusMasks (toggle (toggle r i) j) i = true ∧
      selected plusMasks (toggle (toggle r i) j) j = true) := by
  revert i j
  fin_cases r <;> decide

private theorem countMinus :
    (∑ r : Residue, (directions minusMasks r).card) = 139 := by decide

private theorem countPlus :
    (∑ r : Residue, (directions plusMasks r).card) = 132 := by decide

def shift (v : Fin 6 → ℤ) (sign : ℤ) (i : Fin 6) : Fin 6 → ℤ :=
  fun j => v j + if j = i then sign else 0

def parity (v : Fin 6 → ℤ) (i : Fin 6) : Bool := decide (v i % 2 = 1)

def residue (v : Fin 6 → ℤ) : Residue :=
  ((BitVec.ofBool (parity v 4) ++ BitVec.ofBool (parity v 3) ++
    BitVec.ofBool (parity v 2) ++ BitVec.ofBool (parity v 1) ++
    BitVec.ofBool (parity v 0)) : BitVec 5).toFin

private theorem parity_step (v : Fin 6 → ℤ) (i j : Fin 6) :
    parity (shift v (-1) i) j = (parity v j ^^ decide (j = i)) := by
  by_cases h : j = i
  · subst j
    change decide ((v i + (if i = i then -1 else 0)) % 2 = 1) =
      (decide (v i % 2 = 1) ^^ decide (i = i))
    rw [if_pos rfl]
    by_cases hv : v i % 2 = 1
    · have he : (v i + -1) % 2 ≠ 1 := by omega
      simp only [he, hv, decide_false, decide_true] <;> rfl
    · have he : (v i + -1) % 2 = 1 := by omega
      simp only [he, hv, decide_true, decide_false] <;> rfl
  · simp [parity, shift, h]

private theorem residue_bit (v : Fin 6 → ℤ) (k : Fin 5) :
    (bits (residue v)).getLsbD k = parity v k.castSucc := by
  fin_cases k <;>
    simp only [residue, bits, BitVec.ofFin_toFin, BitVec.getLsbD_append,
      BitVec.getLsbD_ofBool] <;> rfl

private theorem residue_step (v : Fin 6 → ℤ) (s : Residue) (i : Fin 6) :
    translate s (residue (shift v (-1) i)) = toggle (translate s (residue v)) i := by
  unfold translate toggle
  apply congrArg (fun b : BitVec 5 => b.toFin)
  rw [show bits ((bits s ^^^ bits (residue v)).toFin) = _ from BitVec.ofFin_toFin _]
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  let p : Fin 5 := ⟨k, hk⟩
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_twoPow]
  change ((bits s).getLsbD p ^^ (bits (residue (shift v (-1) i))).getLsbD p) =
    (((bits s).getLsbD p ^^ (bits (residue v)).getLsbD p) ^^
      (decide (i.val < 5) && decide (i.val = k)))
  rw [residue_bit, residue_bit, parity_step]
  have he : (decide (i.val < 5) && decide (i.val = k)) = decide (p.castSucc = i) := by
    by_cases h : p.castSucc = i
    · have hv : i.val = k := (congrArg Fin.val h).symm
      simp [h, hv, hk]
    · have hv : i.val ≠ k := fun hh => h (Fin.ext hh.symm)
      simp [h, hv]
  rw [he, Bool.xor_assoc]

private theorem shift_injective (v : Fin 6 → ℤ) {sign : ℤ} (hs : sign ≠ 0) :
    Function.Injective (shift v sign) := by
  intro i j h
  by_contra hij
  have he := congrFun h i
  simp [shift, hij] at he
  exact hs he

-- Two distinct common neighbors force the two coordinate directions to cross.
private theorem crossed {v w : Fin 6 → ℤ} {i j k l : Fin 6} (hij : i ≠ j)
    (hi : shift v (-1) i = shift w 1 k) (hj : shift v (-1) j = shift w 1 l) : i = l := by
  have h₁ := congrFun hi i
  have h₂ := congrFun hj i
  change v i + (if i = i then -1 else 0) = w i + (if i = k then 1 else 0) at h₁
  change v i + (if i = j then -1 else 0) = w i + (if i = l then 1 else 0) at h₂
  by_contra hil
  have h₃ : v i = w i := by simpa [hij, hil] using h₂
  rw [if_pos rfl] at h₁
  by_cases hik : i = k
  · rw [if_pos hik] at h₁
    omega
  · rw [if_neg hik] at h₁
    omega

private theorem opposite {v w : Fin 6 → ℤ} {i j : Fin 6}
    (hi : shift v (-1) i = shift w 1 j) :
    w = shift (shift v (-1) i) (-1) j := by
  funext k
  have hk := congrFun hi k
  change v k + (if k = i then -1 else 0) = w k + (if k = j then 1 else 0) at hk
  change w k = v k + (if k = i then -1 else 0) + (if k = j then -1 else 0)
  by_cases h : k = j <;> simp only [h, if_true, if_false] at * <;> omega

private theorem layer_mem {N : ℕ} {a : ℤ} {v : Fin 6 → ℤ} :
    v ∈ latticeLayer 6 N a ↔
      (∀ i, -(N : ℤ) ≤ v i ∧ v i ≤ N) ∧ (∑ i, v i) = a := by
  simp [latticeLayer, Fintype.mem_piFinset]

private theorem layer_card_eq (N : ℕ) :
    (latticeLayer 6 N (-1)).card = (latticeLayer 6 N 1).card := by
  classical
  refine Finset.card_bij (fun v _ => fun i => -v i) ?_ ?_ ?_
  · intro v hv
    obtain ⟨hb, hs⟩ := layer_mem.mp hv
    refine layer_mem.mpr ⟨fun i => ?_, ?_⟩
    · have hi := hb i
      omega
    · simp [Finset.sum_neg_distrib, hs]
  · intro v _ w _ h
    funext i
    have hi := congrFun h i
    omega
  · intro w hw
    obtain ⟨hb, hs⟩ := layer_mem.mp hw
    refine ⟨fun i => -w i, layer_mem.mpr ⟨fun i => ?_, ?_⟩, ?_⟩
    · have hi := hb i
      omega
    · simp [Finset.sum_neg_distrib, hs]
    · funext i
      simp

private theorem layer_card_pos (N : ℕ) (hN : 0 < N) :
    0 < (latticeLayer 6 N 1).card := by
  apply Finset.card_pos.mpr
  refine ⟨fun i => if i = 0 then 1 else 0, layer_mem.mpr ⟨fun i => ?_, ?_⟩⟩
  · split <;> omega
  · simp

private def neighbors (masks : Array ℕ) (s : Residue) (sign : ℤ) (v : Fin 6 → ℤ) :
    Finset (Fin 6 → ℤ) :=
  (directions masks (translate s (residue v))).image (shift v sign)

private theorem neighbors_subset (masks : Array ℕ) (s : Residue) (sign : ℤ) (v : Fin 6 → ℤ) :
    neighbors masks s sign v ⊆ shiftedNeighbors v sign := by
  intro x hx
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

private theorem neighbors_inter (s : Residue) (v w : Fin 6 → ℤ) :
    (neighbors minusMasks s (-1) v ∩ neighbors plusMasks s 1 w).card ≤ 1 := by
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  by_contra hxy
  obtain ⟨hxm, hxp⟩ := Finset.mem_inter.mp hx
  obtain ⟨hym, hyp⟩ := Finset.mem_inter.mp hy
  obtain ⟨i, hi, hix⟩ := Finset.mem_image.mp hxm
  obtain ⟨j, hj, hjy⟩ := Finset.mem_image.mp hym
  obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hxp
  obtain ⟨l, hl, hly⟩ := Finset.mem_image.mp hyp
  have hij : i ≠ j := by
    intro h
    subst j
    exact hxy (hix.symm.trans hjy)
  have h₁ := hix.trans hkx.symm
  have h₂ := hjy.trans hly.symm
  have hl' : i = l := crossed hij h₁ h₂
  have hk' : j = k := crossed hij.symm h₂ h₁
  subst l
  subst k
  have hw : translate s (residue w) = toggle (toggle (translate s (residue v)) i) j := by
    rw [opposite h₁, residue_step, residue_step]
  rw [hw] at hk hl
  simp only [directions, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj hk hl
  exact certificate _ _ _ hij ⟨hi, hj, hl, hk⟩

private theorem translate_twice (s r : Residue) : translate (translate s r) r = s := by
  change (bits ((bits s ^^^ bits r).toFin) ^^^ bits r).toFin = s
  rw [show bits ((bits s ^^^ bits r).toFin) = _ from BitVec.ofFin_toFin _,
    BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  rfl

private def translateEquiv (r : Residue) : Residue ≃ Residue where
  toFun s := translate s r
  invFun s := translate s r
  left_inv s := translate_twice s r
  right_inv s := translate_twice s r

-- For each vertex, translation ranges over all rows of the table exactly once.
private theorem count_shifts (masks : Array ℕ) (sign : ℤ) (hs : sign ≠ 0)
    (S : Finset (Fin 6 → ℤ)) :
    (∑ s : Residue, ∑ v ∈ S, (neighbors masks s sign v).card) =
      S.card * ∑ s : Residue, (directions masks s).card := by
  rw [Finset.sum_comm]
  calc
    (∑ v ∈ S, ∑ s : Residue, (neighbors masks s sign v).card) =
        ∑ _v ∈ S, ∑ s : Residue, (directions masks s).card := by
      refine Finset.sum_congr rfl fun v _ => ?_
      simp only [neighbors, Finset.card_image_of_injective _ (shift_injective v hs)]
      exact (translateEquiv (residue v)).sum_comp fun s => (directions masks s).card
    _ = _ := by simp

private theorem strict_threshold :
    1 + (Real.sqrt 6)⁻¹ + 1 / 1000 < (271 / 192 : ℝ) := by
  have hs : (61 / 25 : ℝ) ≤ Real.sqrt 6 := by
    apply (Real.le_sqrt (by norm_num) (by norm_num)).2
    norm_num
  have hi : (Real.sqrt 6)⁻¹ ≤ (61 / 25 : ℝ)⁻¹ :=
    (inv_le_inv₀ (by positivity) (by norm_num)).2 hs
  norm_num at hi ⊢
  linarith

private theorem compare_counts (a : Residue → ℕ) (m : ℕ) (hm : 0 < m)
    (hcount : (∑ s : Residue, a s) = 271 * m)
    (hbound : ∀ s, (a s : ℝ) / (6 * m) ≤ 1 + (Real.sqrt 6)⁻¹ + 1 / 1000) : False := by
  have hmreal : (0 : ℝ) < m := by exact_mod_cast hm
  have hden : (0 : ℝ) < 6 * m := mul_pos (by norm_num) hmreal
  have hterm (s : Residue) : (a s : ℝ) < (271 / 32 : ℝ) * m := by
    have ht := (div_lt_iff₀ hden).mp ((hbound s).trans_lt strict_threshold)
    calc
      (a s : ℝ) < (271 / 192 : ℝ) * (6 * m) := ht
      _ = (271 / 32 : ℝ) * m := by ring
  have hsum := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun s _ => hterm s)
  have hcast : (∑ s : Residue, (a s : ℝ)) = 271 * m := by exact_mod_cast hcount
  rw [hcast, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hrhs : (32 : ℝ) * ((271 / 32 : ℝ) * m) = 271 * m := by ring
  change (271 : ℝ) * m < 32 * ((271 / 32 : ℝ) * m) at hsum
  rw [hrhs] at hsum
  exact (lt_irrefl _ hsum)

end OMA.Mo507835

open OMA.S_mo_507835 OMA.Mo507835

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507835.main) := by
  intro h
  obtain ⟨N, hN, hbound⟩ := h 6 (by decide) (1 / 1000) (by norm_num)
  let S := latticeLayer 6 N 1
  let T := latticeLayer 6 N (-1)
  let total (s : Residue) : ℕ :=
    (∑ v ∈ S, (neighbors minusMasks s (-1) v).card) +
      (∑ w ∈ T, (neighbors plusMasks s 1 w).card)
  have hS : 0 < S.card := layer_card_pos N hN
  apply compare_counts total S.card hS
  · dsimp only [total]
    rw [Finset.sum_add_distrib, count_shifts minusMasks (-1) (by decide),
      count_shifts plusMasks 1 (by decide), countMinus, countPlus]
    change S.card * 139 + (latticeLayer 6 N (-1)).card * 132 = 271 * S.card
    rw [layer_card_eq]
    change S.card * 139 + S.card * 132 = 271 * S.card
    omega
  · intro s
    exact hbound N le_rfl (neighbors minusMasks s (-1)) (neighbors plusMasks s 1)
      (fun v _ => neighbors_subset _ _ _ v) (fun w _ => neighbors_subset _ _ _ w)
      (fun v _ w _ => neighbors_inter s v w)
