import OMAStatements.S_mo_219194
import Mathlib

/-!
A randomized circulant lift of a binary mask produces sparse matrices with
exact prescribed row and column weights. The method of replacing ones by
circulant permutation matrices is classical (e.g. Chen, Tanner, Zhang and Fossorier,
Construction of Irregular LDPC Codes by Quasi-Cyclic Extension, doi:10.1109/TIT.2007.892805).
Here the shift in block (i,j) is K i j plus a freely sampled integer in [0,B].
The size bounds below guarantee no four-cycle for *every* choice of noises.
Independent uniform noises therefore need no rejection step. This is a
distribution on a family of matrices, not a uniform sampler over all matrices
with the requested margins.

At lift size 100000 the displayed mask gives 500000 rows and 1000000 columns.
Taking K=2000 and B=999 allows 1000 choices in each occupied block. To emit the
matrix, iterate over the occupied base positions and the fiber index and write
one neighbor per iteration. Storage and work for this edge list are linear
in the number of output ones. Other masks give their own degree profiles.
-/

namespace SparseLift
variable {R C G : Type*} [AddCommGroup G]

def Inc (mask : R → C → Prop) (shift : R → C → G) (r : R × G) (c : C × G) :=
  mask r.1 c.1 ∧ r.2 + shift r.1 c.1 = c.2

/-- Each base neighbor contributes exactly one lifted neighbor. -/
def rowEquiv (mask : R → C → Prop) (s : R → C → G) (r : R × G) :
    {c // Inc mask s r c} ≃ {j // mask r.1 j} where
  toFun c := ⟨c.val.1,c.property.1⟩
  invFun j := ⟨(j.val,r.2+s r.1 j.val),j.property,rfl⟩
  left_inv c := Subtype.ext (Prod.ext rfl c.property.2)
  right_inv _ := rfl

def colEquiv (mask : R → C → Prop) (s : R → C → G) (c : C × G) :
    {r // Inc mask s r c} ≃ {i // mask i c.1} where
  toFun r := ⟨r.val.1,r.property.1⟩
  invFun i := ⟨(i.val,c.2-s i.val c.1),i.property,sub_add_cancel _ _⟩
  left_inv r := Subtype.ext (Prod.ext rfl (by change c.2 - s r.val.1 c.1 = r.val.2; rw [← r.property.2]; abel))
  right_inv _ := rfl

theorem overlap (mask : R → C → Prop) (s : R → C → G)
    (sep : ∀ i k j l, i ≠ k → j ≠ l → s i j - s k j - s i l + s k l ≠ 0)
    {r t : R × G} {c d : C × G} (cd : c ≠ d)
    (a : Inc mask s r c) (b : Inc mask s t c)
    (e : Inc mask s r d) (f : Inc mask s t d) : r = t := by
  have hj : c.1 ≠ d.1 := by
    intro h
    exact cd (Prod.ext h (by rw [← a.2, ← e.2,h]))
  by_cases h : r.1 = t.1
  · apply Prod.ext h
    have eq := a.2.trans b.2.symm
    rw [h] at eq
    exact add_right_cancel eq
  · exfalso
    apply sep _ _ _ _ h hj
    obtain ⟨_,ha⟩ := a
    obtain ⟨_,hb⟩ := b
    obtain ⟨_,he⟩ := e
    obtain ⟨_,hf⟩ := f
    linear_combination (norm := abel) ha - hb - he + hf

def exponent {M N B : ℕ} (K : ℕ) (noise : Fin (M+1) → Fin (N+1) → Fin (B+1))
    (i : Fin (M+1)) (j : Fin (N+1)) : ℤ :=
  K * (i.val : ℤ) * j.val + (noise i j).val

theorem separated {M N B K L : ℕ} (hk : 2*B < K) (hl : K*M*N+2*B < L)
    (noise : Fin (M+1) → Fin (N+1) → Fin (B+1)) (i k : Fin (M+1)) (j l : Fin (N+1))
    (hik : i ≠ k) (hjl : j ≠ l) :
    (exponent K noise i j : ZMod L) - exponent K noise k j -
      exponent K noise i l + exponent K noise k l ≠ 0 := by
  let x : ℤ := (i.val-k.val : ℤ)*(j.val-l.val : ℤ)
  let δ : ℤ := ((noise i j).val : ℤ) - (noise k j).val - (noise i l).val + (noise k l).val
  have hx : x ≠ 0 := by
    apply mul_ne_zero <;> apply sub_ne_zero.mpr <;> exact_mod_cast
      (show _ from (Fin.val_ne_of_ne (by assumption)))
  have hi : |(i.val-k.val : ℤ)| ≤ (M : ℤ) := by
    rw [abs_le]; have := i.isLt; have := k.isLt; omega
  have hj : |(j.val-l.val : ℤ)| ≤ (N : ℤ) := by
    rw [abs_le]; have := j.isLt; have := l.isLt; omega
  have hxb : |x| ≤ (M : ℤ)*N := by
    dsimp [x]; rw [abs_mul]; exact mul_le_mul hi hj (abs_nonneg _) (by positivity)
  have hd : |δ| ≤ (2 : ℤ)*B := by
    dsimp [δ]; rw [abs_le]; have := (noise i j).isLt; have := (noise k j).isLt
    have := (noise i l).isLt; have := (noise k l).isLt; omega
  have hk' : (2 : ℤ)*B < K := by exact_mod_cast hk
  have hl' : (K : ℤ)*(M*N)+2*B < L := by simpa [mul_assoc] using (show (K : ℤ)*M*N+2*B < L by exact_mod_cast hl)
  intro h
  have hcast : (((K : ℤ)*x+δ : ℤ) : ZMod L) = 0 := by
    push_cast
    dsimp [x,δ]; simp only [Int.cast_add,Int.cast_mul,Int.cast_sub,Int.cast_natCast]
    unfold exponent at h
    push_cast at h
    linear_combination h
  have hz := Int.eq_zero_of_abs_lt_dvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcast)
    (calc |(K : ℤ)*x+δ| ≤ |(K : ℤ)*x|+|δ| := abs_add_le _ _
          _ ≤ (K : ℤ)*(M*N)+2*B := by rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ K)]; gcongr
          _ < L := hl')
  have habs : |(K : ℤ)*x| = |δ| := by rw [show (K : ℤ)*x = -δ by linarith,abs_neg]
  rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ K)] at habs
  have hone : (1:ℤ) ≤ |x| := by rcases lt_or_gt_of_ne hx with h | h <;> simp [abs_of_neg,abs_of_pos,h] <;> omega
  nlinarith

/-- Counting a weight class after replication only multiplies its size by
the number of fiber coordinates. -/
def classEquiv {ι α : Type*} (w : ι → ℕ) (d : ℕ) :
    {p : ι × α // w p.1 = d} ≃ {i // w i = d} × α where
  toFun p := (⟨p.val.1,p.property⟩,p.val.2)
  invFun p := ⟨(p.1.val,p.2),p.1.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev Mask (i : Fin 5) (j : Fin 10) := OMA.S_mo_219194.H i j = 1
abbrev Noise := Fin 5 → Fin 10 → Fin 1000
abbrev Shift (e : Noise) (i : Fin 5) (j : Fin 10) : ZMod 100000 :=
  (exponent (M:=4) (N:=9) (B:=999) 2000 e i j : ℤ)
abbrev Edge (e : Noise) := Inc Mask (Shift e)

theorem million_overlap (noise : Noise)
    {r t : Fin 5 × ZMod 100000} {c d : Fin 10 × ZMod 100000} (cd : c ≠ d)
    (a : Edge noise r c) (b : Edge noise t c) (e : Edge noise r d) (f : Edge noise t d) :
    r = t :=
  overlap _ _ (separated (M:=4) (N:=9) (K:=2000) (B:=999) (L:=100000)
    (by decide) (by decide) noise) cd a b e f

def baseRow (i : Fin 5) := Fintype.card {j // Mask i j}
def baseCol (j : Fin 10) := Fintype.card {i // Mask i j}

theorem row_weight (noise : Noise) (r : Fin 5 × ZMod 100000) :
    Nat.card {c // Edge noise r c} = baseRow r.1 := by
  rw [Nat.card_congr (rowEquiv Mask (Shift noise) r),Nat.card_eq_fintype_card]; rfl
theorem col_weight (noise : Noise) (c : Fin 10 × ZMod 100000) :
    Nat.card {r // Edge noise r c} = baseCol c.1 := by
  rw [Nat.card_congr (colEquiv Mask (Shift noise) c),Nat.card_eq_fintype_card]; rfl

private theorem weight_count {ι : Type*} (w : ι → ℕ) (d : ℕ) :
    Nat.card {p : ι × ZMod 100000 // w p.1 = d} =
      Nat.card {i // w i = d} * 100000 := by
  rw [Nat.card_congr (classEquiv w d),Nat.card_prod]
  simp [Nat.card_eq_fintype_card]

theorem million_profile (e : Noise) :
    Nat.card {r : Fin 5 × ZMod 100000 // Nat.card {c // Edge e r c} = 4} = 200000 ∧
    Nat.card {r : Fin 5 × ZMod 100000 // Nat.card {c // Edge e r c} = 5} = 300000 ∧
    Nat.card {c : Fin 10 × ZMod 100000 // Nat.card {r // Edge e r c} = 2} = 700000 ∧
    Nat.card {c : Fin 10 × ZMod 100000 // Nat.card {r // Edge e r c} = 3} = 300000 := by
  simp only [row_weight,col_weight]
  rw [weight_count baseRow 4,weight_count baseRow 5,weight_count baseCol 2,weight_count baseCol 3]
  simp only [Nat.card_eq_fintype_card]
  decide +kernel

end SparseLift

theorem OMA.solution : type_of% @OMA.S_mo_219194.main := by decide +kernel
