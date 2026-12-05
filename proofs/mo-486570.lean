import OMAStatements.S_mo_486570
import Mathlib
open OMA.S_mo_486570
private def levels : Nat → F
 | 0 => .bot
 | k+1 => .disj (.var k) (.imp (.var k) (levels k))
private theorem step {m} (w : Nat → C m) (k) : ev w (levels k) < ev w (levels (k+1)) ∨ ev w (levels (k+1)) = ⊤ := by
 simp only [levels,ev,gi]
 by_cases h : w k ≤ ev w (levels k)
 · simp [h]
 · have hlt : ev w (levels k) < w k := lt_of_not_ge h
   exact Or.inl (lt_of_lt_of_le hlt (le_max_left ..))
private theorem monoT {m} (w : Nat → C m) : Monotone (fun k => ev w (levels k)) := by
 apply monotone_nat_of_le_succ; intro k; rcases step w k with h|h
 · exact h.le
 · rw [h]; exact le_top
private def tag {n} (i : C n) := if i = ⊤ then F.imp .bot .bot else levels i.val
private def f {m n} (w : Nat → C m) (i : C n) := ev w (tag i)
@[simp] private theorem ft {m n} (w : Nat → C m) : f w (⊤ : C n) = ⊤ := by simp [f,tag,ev,gi]
@[simp] private theorem fz {m n} (w : Nat → C m) : f w (0 : C n) = 0 := by simp [f,tag,ev,levels,gi]
private theorem growth {m n} (w : Nat → C m) {i j : C n} (h : i < j) : f w i < f w j ∨ f w j = ⊤ := by
 by_cases hj : j = ⊤
 · simp [hj]
 have hi : i ≠ ⊤ := ne_top_of_lt h
 simp only [f,tag,if_neg hi,if_neg hj]
 have hh := (monoT w) (show i.val+1 ≤ j.val from h)
 rcases step w i.val with hs|hs
 · exact Or.inl (lt_of_lt_of_le hs hh)
 · exact Or.inr (top_unique (hs ▸ hh))
private theorem fm {m n} (w : Nat → C m) : Monotone (f (n:=n) w) := by
 intro i j h; rcases h.lt_or_eq with h|rfl
 · rcases growth w h with l|l
   · exact l.le
   · rw [l]; exact le_top
 · rfl
private theorem transport {m n} (w : Nat → C m) (v : Nat → C n) (p : F) : ev w (OMA.S_mo_486570.sub (fun x => tag (v x)) p) = f w (ev v p) := by
 induction p with
 | var => rfl
 | bot => simp [OMA.S_mo_486570.sub,ev]
 | conj a b ha hb => simp only [OMA.S_mo_486570.sub,ev,ha,hb,(fm w).map_min]
 | disj a b ha hb => simp only [OMA.S_mo_486570.sub,ev,ha,hb,(fm w).map_max]
 | imp a b ha hb =>
   simp only [OMA.S_mo_486570.sub,ev,ha,hb,gi]
   by_cases h : ev v a ≤ ev v b
   · simp [h,fm w h]
   · rcases growth w (lt_of_not_ge h) with l|l
     · simp [h,not_le_of_gt l]
     · simp [h,l,eq_comm]
private def realV (n k : Nat) : C n := ⟨min (k+1) (n+1), by omega⟩
private theorem realizes (n k) (hk : k ≤ n) : (ev (realV n) (levels k)).val = k := by
 induction k with
 | zero => rfl
 | succ k ih =>
   have hv : (realV n k).val = k+1 := min_eq_left (by omega)
   have hi := ih (by omega)
   have hl : ev (realV n) (levels k) < realV n k := Fin.lt_iff_val_lt_val.mpr (by omega)
   simp [levels,ev,gi,not_le_of_gt hl,max_eq_left hl.le,hv]
private theorem fid {n} (i : C n) : f (realV n) i = i := by
 by_cases h : i = ⊤
 · simp [h]
 have hv : i.val < n+1 := (show i < Fin.last (n+1) from lt_top_iff_ne_top.mpr h)
 simp only [f,tag,if_neg h]; exact Fin.ext (realizes n _ (by omega))
theorem OMA.solution : type_of% @OMA.S_mo_486570.main := by
 intro Γ a adm n v hp
 have hv := adm (fun x => tag (v x)) (by intro p h m w; rw [transport,hp p h,ft]) n (realV n)
 rwa [transport,fid] at hv
