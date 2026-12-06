import OMAStatements.S_mo_375819
import Mathlib
open OMA.S_mo_375819
private theorem tt {n} (a b : Bool) (v : V n) : twist a (twist b v) = twist (xor a b) v := by cases a <;> cases b <;> funext k <;> simp [twist]
private theorem invt {n} (a : Bool) (v : V n) : twist a (twist a v) = v := by cases a <;> funext k <;> simp [twist]
private theorem ts {n} (a : Bool) (c : ℂ) (v : V n) : twist a (c • v) = (if a then star c else c) • twist a v := by cases a <;> ext k <;> simp [twist, smul_eq_mul, mul_comm]
private theorem ta {n} (a : Bool) (v z : V n) : twist a (v+z) = twist a v + twist a z := by cases a <;> ext k <;> simp [twist]
private theorem tn {n} (a : Bool) (v : V n) : (∑ k, ‖twist a v k‖ ^ 2) = ∑ k, ‖v k‖ ^ 2 := by cases a <;> simp [twist]
private theorem tc {n} (a : Bool) : Continuous (@twist n a) := by cases a <;> unfold twist <;> simp only [Bool.false_eq_true, if_false, if_true] <;> fun_prop
theorem OMA.solution : type_of% @OMA.S_mo_375819.main := by
 intro Y I _ n hn U ho hc w f hw hww hf horth hff
 constructor
 · rintro ⟨a, _, hu, _, _, hq⟩ i j y hi hj c v
   have h := hq i j y hi hj false
   simp only [Bool.false_xor] at h
   change f i j y (c • v) = _
   rw [show f i j y (c • v) = _ from h (c • v), (hu i j y hi hj false).2.2.1, ts, ← h v] <;> rfl
 · intro h
   let a i j y s (v : V n) := twist (xor s (w i j y)) (f i j y (twist s v))
   refine ⟨a, ?_, ?_, ?_, ?_, ?_⟩
   · intro i j s v
     have H : Continuous (fun p : Bool × V n => twist (xor s p.1) p.2) := continuous_prod_of_discrete_left.mpr (fun b => @tc n (xor s b))
     exact H.comp_continuousOn ((hw i j).prodMk (hf i j (twist s v)))
   · intro i j y hi hj s
     obtain ⟨hb, ha, _, hh⟩ := horth i j y hi hj
     have bij (b : Bool) : Function.Bijective (@twist n b) := Function.Involutive.bijective (@invt n b)
     refine ⟨(bij _).comp (hb.comp (bij s)), ?_, ?_, ?_⟩
     · intro u v; simp only [a, ta, ha]
     · intro c v; simp only [a, ts, h i j y hi hj]; cases s <;> cases w i j y <;> simp
     · intro v; simp only [a, tn, hh]
   · intro i j k y hi hj hk s v
     simp only [a, invt, hff i j k y hi hj hk, hww i j k y hi hj hk, Bool.xor_assoc, Bool.xor_comm (w j k y) (w i j y)]
   · intro i j y hi hj s v
     simp only [a, tt]; cases s <;> cases w i j y <;> rfl
   · intro i j y hi hj s v; simp only [a, invt]
