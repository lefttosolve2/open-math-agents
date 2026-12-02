import OMAStatements.S_mo_334845
import Mathlib
open OMA.S_mo_334845 Set
private def pt (a : ℝ) (i j : ℕ) : P := (i+a,j+a)
private lemma inCell {a : ℝ} (ha : 0<a) (hb : a≤1) (i j k l : ℕ) : pt a i j ∈ cell k l ↔ i=k ∧ j=l := by
  change (((k : ℝ) < (i : ℝ) + a ∧ (i : ℝ) + a ≤ (k : ℝ) + 1) ∧ ((l : ℝ) < (j : ℝ) + a ∧ (j : ℝ) + a ≤ (l : ℝ) + 1)) ↔ _
  constructor
  · rintro ⟨⟨h,h'⟩,hh,hh'⟩
    have hki : k < i+1 := by exact_mod_cast (show (k:ℝ) < (i:ℝ)+1 by linarith)
    have hik : i < k+1 := by exact_mod_cast (show (i:ℝ) < (k:ℝ)+1 by linarith)
    have hlj : l < j+1 := by exact_mod_cast (show (l:ℝ) < (j:ℝ)+1 by linarith)
    have hjl : j < l+1 := by exact_mod_cast (show (j:ℝ) < (l:ℝ)+1 by linarith)
    omega
  · rintro ⟨rfl,rfl⟩; constructor <;> constructor <;> linarith
private def orchard (a : ℝ) : Set P := {p | ∃ i j, p = pt a i j ∨ p = pt 1 i j}
private lemma good {a : ℝ} (ha : 0<a) (hb : a<1) : planted 2 (orchard a) := by
  constructor
  · rintro _ ⟨i,j,rfl|rfl⟩ <;> refine ⟨i,j,?_⟩
    · exact (inCell ha hb.le ..).2 ⟨rfl,rfl⟩
    · exact (inCell zero_lt_one le_rfl ..).2 ⟨rfl,rfl⟩
  · intro i j
    have h : orchard a ∩ cell i j = {pt a i j, pt 1 i j} := by
      ext p; constructor
      · rintro ⟨⟨k,l,rfl|rfl⟩,hc⟩
        · obtain ⟨rfl,rfl⟩ := (inCell ha hb.le ..).1 hc; simp
        · obtain ⟨rfl,rfl⟩ := (inCell zero_lt_one le_rfl ..).1 hc; simp
      · rintro (rfl|h)
        · exact ⟨⟨i,j,Or.inl rfl⟩,(inCell ha hb.le ..).2 ⟨rfl,rfl⟩⟩
        · obtain rfl := mem_singleton_iff.mp h
          exact ⟨⟨i,j,Or.inr rfl⟩,(inCell zero_lt_one le_rfl ..).2 ⟨rfl,rfl⟩⟩
    rw [h]; have hn : pt a i j ≠ pt 1 i j := by intro e; have := congrArg Prod.fst e; simp [pt] at this; linarith
    exact Set.encard_pair hn
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334845.main) := by
  intro H
  obtain ⟨A,hA,hmax⟩ := H 2 (by decide)
  have hc := hA.2 0 0
  obtain ⟨p,hp,hcell,hne⟩ : ∃ p ∈ A, p ∈ cell 0 0 ∧ p ≠ (1,1) := by
    by_contra! h
    have hs : A ∩ cell 0 0 ⊆ {(1,1)} := fun x hx => h x hx.1 hx.2
    have := encard_mono hs; simp [hc] at this
  change (_ ∧ _) ∧ (_ ∧ _) at hcell
  norm_num at hcell
  let r := Real.sqrt (OMA.S_mo_334845.sq 0 p)
  have hs : r^2 = OMA.S_mo_334845.sq 0 p := Real.sq_sqrt (by unfold OMA.S_mo_334845.sq; positivity)
  have hr := Real.sqrt_nonneg (sq 0 p)
  have hl : r^2 < 2 := by
    rw [hs]; simp [OMA.S_mo_334845.sq]; rcases hcell with ⟨⟨hx,hx'⟩,hy,hy'⟩
    have hh : p.1 < 1 ∨ p.2 < 1 := by by_contra! hh; apply hne; ext <;> simp <;> linarith [hh.1,hh.2]
    rcases hh with hh|hh <;> nlinarith [sq_nonneg (1-p.1),sq_nonneg (1-p.2),mul_nonneg (sub_nonneg.mpr hx') hx.le,mul_nonneg (sub_nonneg.mpr hy') hy.le]
  let b := r / Real.sqrt 2
  have h2 := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hpos : 0<Real.sqrt 2 := by positivity
  have hb : 0≤b := div_nonneg hr hpos.le
  have he : b * Real.sqrt 2 = r := div_mul_cancel₀ _ hpos.ne'
  have hbs : 2*b^2 = r^2 := by rw [← he,mul_pow,h2]; ring
  let a := (1+b)/2
  have hba : b<a := by dsimp [a]; nlinarith
  have ha : 0<a := lt_of_le_of_lt hb hba
  have hu : a<1 := by dsimp [a]; nlinarith
  have hem : visible A r = ∅ := by apply eq_empty_iff_forall_notMem.mpr; intro x hx; linarith [hx.2.1 p hp]
  have hv : pt a 0 0 ∈ visible (orchard a) r := by
    have low : ∀ q ∈ orchard a, a ≤ q.1 ∧ a ≤ q.2 := by
      rintro q ⟨i,j,rfl|rfl⟩ <;> simp only [pt] <;> constructor <;> first | positivity | linarith [Nat.cast_nonneg (α := ℝ) i,Nat.cast_nonneg (α := ℝ) j]
    refine ⟨⟨0,0,Or.inl rfl⟩,?_,(a-b,a-b),?_,?_,?_⟩
    · intro q hq; obtain ⟨hx,hy⟩ := low q hq
      simp [OMA.S_mo_334845.sq]; nlinarith [sq_lt_sq' (show -q.1 < b by linarith) (show b < q.1 by linarith),sq_lt_sq' (show -q.2 < b by linarith) (show b < q.2 by linarith)]
    · simp [OMA.S_mo_334845.sq,pt]; linarith
    · intro t ht q hq; obtain ⟨hx,hy⟩ := low q hq
      have ht' := mul_lt_mul_of_pos_right ht.2 (sub_pos.mpr hba)
      simp only [OMA.S_mo_334845.sq,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]; nlinarith [sq_lt_sq' (show -(q.1-t*(a-b)) < b by nlinarith) (show b < q.1-t*(a-b) by nlinarith),sq_lt_sq' (show -(q.2-t*(a-b)) < b by nlinarith) (show b < q.2-t*(a-b) by nlinarith)]
    · intro q hq hne'; obtain ⟨hx,hy⟩ := low q hq
      have H : a < q.1 ∨ a < q.2 := by by_contra! hh; apply hne'; ext <;> simp [pt] <;> linarith [hh.1,hh.2]
      simp only [OMA.S_mo_334845.sq]; rcases H with h|h <;> nlinarith [sq_nonneg (q.1-a),sq_nonneg (q.2-a),mul_nonneg hb (sub_nonneg.mpr hx),mul_nonneg hb (sub_nonneg.mpr hy),sq_pos_of_pos (sub_pos.mpr h)]
  have hm := hmax _ (good ha hu) r hr
  rw [hem,encard_empty,le_zero_iff,encard_eq_zero] at hm
  simpa [hm] using hv
