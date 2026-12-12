import OMAStatements.S_oeis_a306599

/-!
Reduction of OEIS A306599. Credit: @Aranduil

For a fixed first palindrome time, a counterexample to a smaller delay
bound has a computable bound on initial width. We remove matching
intervals at the two ends of every row of the trajectory. The positions
are counted from the outside so that reversal commutes with removal.
A low carry, a high residual (allowing a leading digit on growth) and the
presence or absence of a prefix mismatch in each row suffice.

All finite witnesses below are checked by the kernel. A finite cutoff
in the time direction is still unknown.
-/
namespace OMA.R_oeis_a306599_R1
open OMA.S_oeis_a306599 Function

section Removal
variable {a b : ℕ} {D : List ℕ → List ℕ}
    (hD : ∀ w : List ℕ, D w = w.take a ++ (w.drop b).take (w.length-b-b) ++
      w.drop (w.length-a))
include hD

lemma shorter (hab : a < b) (w : List ℕ) (h : 2*b ≤ w.length) :
    (D w).length + 2*(b-a) = w.length := by
  rw [hD]
  simp only [List.length_append, List.length_take, List.length_drop]
  omega

lemma reflected (hab : a < b) (w : List ℕ) (h : 2*b ≤ w.length) :
    (D w).reverse = D w.reverse := by
  have hj : w.length-(w.length-a) = a := by omega
  have hk : w.length-b-(w.length-b-b) = b := by omega
  have mid : ((w.drop b).take (w.length-b-b)).reverse =
      (w.reverse.drop b).take (w.length-b-b) := by
    rw [List.drop_reverse,List.take_reverse,List.length_take, min_eq_left (by omega),
      hk,List.drop_take]
  rw [hD,hD,List.length_reverse,List.reverse_append,List.reverse_append,
    List.take_reverse,mid,List.drop_reverse (xs := w) (i := w.length-a),hj,List.append_assoc]

lemma keepPal (hab : a < b) (w : List ℕ) (h : 2*b ≤ w.length)
    (same : (w.take a = w.reverse.take a) ↔ (w.take b = w.reverse.take b)) :
    (D w).reverse = D w ↔ w.reverse = w := by
  rw [reflected hD hab w h]
  refine ⟨fun e => ?_, fun e => congrArg D e⟩
  rw [hD,hD,List.length_reverse,List.append_assoc,List.append_assoc] at e
  have hl : (w.reverse.take a).length = (w.take a).length := by simp
  have h1 := same.mp (List.append_inj_left e hl).symm
  have h2 := List.append_inj_right e hl
  have h3 := List.append_inj_left h2 (by simp)
  have h4 : w.reverse.drop (w.length-b) = w.drop (w.length-b) := by
    have := congrArg List.reverse h1
    rw [List.reverse_take,List.reverse_take,List.length_reverse,List.reverse_reverse] at this
    exact this
  have combine (v : List ℕ) (hv : v.length = w.length) :
      v.take b ++ ((v.drop b).take (w.length-b-b) ++ v.drop (w.length-b)) = v := by
    have hx : (v.drop b).drop (w.length-b-b) = v.drop (w.length-b) := by
      rw [List.drop_drop]
      congr 1
      omega
    rw [← hx, List.take_append_drop, List.take_append_drop]
  calc
    w.reverse = _ := (combine w.reverse (by simp)).symm
    _ = _ := by rw [← h1,h3,h4]
    _ = w := combine w rfl

lemma canonical {x : ℕ} (ha : 0 < a) (hab : a < b) (h : 2*b ≤ (Nat.digits 8 x).length) :
    Nat.digits 8 (Nat.ofDigits 8 (D (Nat.digits 8 x))) = D (Nat.digits 8 x) := by
  rw [hD]
  apply Nat.digits_ofDigits _ (by decide)
  · intro l hl
    apply Nat.digits_lt_base (m := x) (by decide)
    simp only [List.mem_append] at hl
    rcases hl with (h|h)|h
    · exact List.mem_of_mem_take h
    · exact List.mem_of_mem_drop (List.mem_of_mem_take h)
    · exact List.mem_of_mem_drop h
  · have hn : x ≠ 0 := by
      intro hx
      rw [hx,Nat.digits_zero,List.length_nil] at h
      omega
    have hne : (Nat.digits 8 x).drop ((Nat.digits 8 x).length-a) ≠ [] := by
      intro hh
      have z := congrArg List.length hh
      rw [List.length_drop, List.length_nil] at z
      omega
    intro hl
    rw [List.getLast_append_of_right_ne_nil _ _ hne,List.getLast_drop]
    exact Nat.getLast_digit_ne_zero 8 hn

lemma removalValue (hab : a < b) (w : List ℕ) (h : 2*b ≤ w.length)
    (hw : ∀ i ∈ w, i < 8) :
    let N := Nat.ofDigits 8 w
    Nat.ofDigits 8 (D w) + 8^a*(N / 8^a) +
        8^(a+(w.length-b-b))*(N / 8^(w.length-b)) =
      N + 8^a*(N / 8^b) + 8^(a+(w.length-b-b))*(N / 8^(w.length-a)) := by
  dsimp only
  have ha : (w.take a).length = a := by
    rw [List.length_take, min_eq_left (by omega)]
  have hc : ((w.drop b).take (w.length-b-b)).length = w.length-b-b := by
    rw [List.length_take,List.length_drop,min_eq_left (by omega)]
  have hd : (w.drop b).drop (w.length-b-b) = w.drop (w.length-b) := by
    rw [List.drop_drop]
    congr 1
    omega
  have he := congrArg (Nat.ofDigits 8) (List.take_append_drop a w)
  rw [Nat.ofDigits_append,ha] at he
  have hf := congrArg (Nat.ofDigits 8) (List.take_append_drop (w.length-b-b) (w.drop b))
  rw [Nat.ofDigits_append,hc,hd] at hf
  simp only [Nat.ofDigits_div_pow_eq_ofDigits_drop _ (show 0 < 8 by decide) w hw]
  rw [hD,Nat.ofDigits_append,Nat.ofDigits_append,List.length_append,ha,hc,← he,← hf]
  rw [pow_add]
  ring

end Removal

lemma width (x : ℕ) :
    (Nat.digits 8 x).length ≤ (Nat.digits 8 (step x)).length ∧
    (Nat.digits 8 (step x)).length ≤ (Nat.digits 8 x).length + 1 := by
  refine ⟨Nat.le_length_digits_le 8 _ _ (by unfold step; omega), ?_⟩
  apply (Nat.digits_length_le_iff (by decide : 1 < 8) _).mpr
  have h := Nat.lt_base_pow_length_digits (b := 8) (m := x) (by decide)
  have he := Nat.ofDigits_lt_base_pow_length (b := 8) (l := (Nat.digits 8 x).reverse)
    (by decide) (by intro i hi; exact Nat.digits_lt_base (by decide) (List.mem_reverse.mp hi))
  rw [List.length_reverse] at he
  rw [pow_succ]
  unfold step
  omega

lemma residual (x y i g : ℕ) (hg : g ≤ 1) :
    let u := 8^g * ((x+y)/8^(i+g))
    let v := x/8^i + y/8^i
    v ≤ u+7 ∧ u ≤ v+1 := by
  have h := Nat.add_div (a := x) (b := y) (show 0 < (8:ℕ)^i by positivity)
  have hl : x/8^i + y/8^i ≤ (x+y)/8^i := by omega
  have hu : (x+y)/8^i ≤ x/8^i + y/8^i+1 := by split at h <;> omega
  dsimp only
  rcases Nat.eq_zero_or_pos g with hz|hz
  · subst g
    simp only [pow_zero,one_mul,Nat.add_zero]
    omega
  · have hh : g = 1 := by omega
    rw [hh,pow_one,pow_succ,← Nat.div_div_eq_div_mul]
    have := Nat.div_add_mod ((x+y)/8^i) 8
    omega

lemma commutes {x a b : ℕ} (ha : 0 < a) (hab : a < b)
    (h : 2*b ≤ (Nat.digits 8 x).length)
    {D : List ℕ → List ℕ} (hD : ∀ w : List ℕ, D w = w.take a ++ (w.drop b).take
      (w.length-b-b) ++ w.drop (w.length-a))
    (hl : let y := Nat.ofDigits 8 (Nat.digits 8 x).reverse
          step x/8^a + (x/8^b + y/8^b) = step x/8^b + (x/8^a + y/8^a))
    (hh : let n := (Nat.digits 8 x).length
          let y := Nat.ofDigits 8 (Nat.digits 8 x).reverse
          let g := (Nat.digits 8 (step x)).length-n
          8^g * (step x/8^(n-a+g)) + (x/8^(n-b) + y/8^(n-b)) =
            8^g * (step x/8^(n-b+g)) + (x/8^(n-a) + y/8^(n-a))) :
    step (Nat.ofDigits 8 (D (Nat.digits 8 x))) =
      Nat.ofDigits 8 (D (Nat.digits 8 (step x))) := by
  let w := Nat.digits 8 x
  let n := w.length
  let y := Nat.ofDigits 8 w.reverse
  let z := step x
  let v := Nat.digits 8 z
  let g := v.length-n
  have hw : 2*b ≤ w.length := h
  have hn : n ≤ v.length := (width x).1
  have hv : 2*b ≤ v.length := le_trans h hn
  have hx := removalValue hD hab w hw (fun i hi => Nat.digits_lt_base (by decide) hi)
  have hy := removalValue hD hab w.reverse (by simp only [List.length_reverse]; exact h)
    (fun i hi => Nat.digits_lt_base (by decide) (List.mem_reverse.mp hi))
  have hz := removalValue hD hab v hv (fun i hi => Nat.digits_lt_base (by decide) hi)
  simp only [w,Nat.ofDigits_digits] at hx
  simp only [v,Nat.ofDigits_digits] at hz
  simp only [List.length_reverse] at hy
  have hb : b ≤ n := by unfold n;omega
  have hvb : (Nat.digits 8 z).length-b = n-b+g := by change v.length-b = _;unfold g;omega
  have hva : (Nat.digits 8 z).length-a = n-a+g := by change v.length-a = _;unfold g;omega
  have hvc : a+((Nat.digits 8 z).length-b-b) = a+(n-b-b)+g := by
    change a+(v.length-b-b) = _
    unfold g
    omega
  rw [hvc,hva,hvb,pow_add _ _ g] at hz
  have h1 := congrArg (fun u : ℕ => 8^a*u) hl
  have h2 := congrArg (fun u : ℕ => 8^(a+(n-b-b))*u) hh
  change Nat.ofDigits 8 (D w) + Nat.ofDigits 8 (Nat.digits 8 (Nat.ofDigits 8 (D w))).reverse =
    Nat.ofDigits 8 (D v)
  have can : Nat.digits 8 (Nat.ofDigits 8 (D w)) = D w := canonical hD ha hab h
  rw [can, reflected hD hab w hw]
  have h3 : z = x + y := rfl
  dsimp only [n,w,v,y,g,z] at hx hy hz h1 h2 h3 ⊢
  linarith only [hx,hy,hz,h1,h2,h3]

/-- At each row, at most 36 boundary states are needed. -/
lemma signature (x : ℕ) :
    ∃ f : ℕ → Fin 2 × Fin 9 × Bool,
      (∀ a b : ℕ, a < b → (f b).2.2 = true → (f a).2.2 = true) ∧ ∀ a b : ℕ, 0 < a → a < b →
      2*b ≤ (Nat.digits 8 x).length →
      ∀ D : List ℕ → List ℕ, (∀ w, D w = w.take a ++ (w.drop b).take (w.length-b-b)
        ++ w.drop (w.length-a)) →
        (f a = f b → step (Nat.ofDigits 8 (D (Nat.digits 8 x))) = Nat.ofDigits 8 (D (Nat.digits 8 (step x)))) ∧
        ((f a).2.2 = (f b).2.2 → (IsOctalPalindrome (Nat.ofDigits 8 (D (Nat.digits 8 x))) ↔ IsOctalPalindrome x)) := by
  let w := Nat.digits 8 x
  let n := w.length
  let y := Nat.ofDigits 8 w.reverse
  let g := (Nat.digits 8 (step x)).length-n
  have hg : g ≤ 1 := Nat.sub_le_iff_le_add.mpr (by rw [Nat.add_comm]; exact (width x).2)
  have hc (i : ℕ) : step x/8^i - (x/8^i+y/8^i) < 2 := by
    change (x+y)/8^i - (x/8^i+y/8^i) < 2
    rw [Nat.add_div (by positivity)]
    split <;> omega
  have hh (i : ℕ) : 8^g * (step x/8^(n-i+g)) + 7 - (x/8^(n-i)+y/8^(n-i)) < 9 := by
    have hu : 8^g * (step x/8^(n-i+g)) ≤ (x/8^(n-i)+y/8^(n-i))+1 :=
      (residual x y (n-i) g hg).2
    omega
  let f : ℕ → Fin 2 × Fin 9 × Bool := fun i =>
    (⟨_,hc i⟩,⟨_,hh i⟩,decide (w.take i = w.reverse.take i))
  refine ⟨f, ?_, ?_⟩
  · intro a b hab he
    dsimp only [f] at he ⊢
    rw [decide_eq_true_eq] at he ⊢
    have := congrArg (List.take a) he
    simpa only [List.take_take,min_eq_left hab.le] using this
  intro a b ha hab h D hD
  constructor
  · intro he
    have hl := congrArg (fun z : Fin 2 × Fin 9 × Bool => z.1.val) he
    have hu := congrArg (fun z : Fin 2 × Fin 9 × Bool => z.2.1.val) he
    dsimp only [f] at hl hu
    apply commutes ha hab h hD
    · have h1 : x/8^a+y/8^a ≤ step x/8^a := Nat.div_add_div_le_add_div
      have h2 : x/8^b+y/8^b ≤ step x/8^b := Nat.div_add_div_le_add_div
      change step x/8^a + (x/8^b + y/8^b) = step x/8^b + (x/8^a + y/8^a)
      omega
    · have h1 : x/8^(n-a)+y/8^(n-a) ≤ 8^g * (step x/8^(n-a+g)) + 7 :=
        (residual x y (n-a) g hg).1
      have h2 : x/8^(n-b)+y/8^(n-b) ≤ 8^g * (step x/8^(n-b+g)) + 7 :=
        (residual x y (n-b) g hg).1
      change 8^g * (step x/8^(n-a+g)) + (x/8^(n-b) + y/8^(n-b)) =
        8^g * (step x/8^(n-b+g)) + (x/8^(n-a) + y/8^(n-a))
      omega
  · intro hp
    dsimp only [f] at hp
    unfold IsOctalPalindrome
    rw [canonical hD ha hab h]
    apply keepPal hD hab w h
    simpa only [decide_eq_decide] using hp

lemma clash (t : ℕ) (f : ℕ → ℕ → Fin 2 × Fin 9 × Bool)
    (mono : ∀ j a b : ℕ, a < b → (f j b).2.2 = true → (f j a).2.2 = true) :
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ b ≤ (t+2)*18^t+1 ∧ ∀ j ≤ t,
      (j < t → f j a = f j b) ∧ (f j a).2.2 = (f j b).2.2 := by
  let R (i : ℕ) := Finset.univ.filter fun j : Fin (t+1) => (f j.val i).2.2 = true
  have hr (i : ℕ) : (R i).card < t+2 := by
    have := Finset.card_filter_le (Finset.univ : Finset (Fin (t+1)))
      (fun j => (f j.val i).2.2 = true)
    simpa only [Finset.card_univ,Fintype.card_fin] using Nat.lt_succ_of_le this
  let G : Fin ((t+2)*18^t+1) → Fin (t+2) × (Fin t → Fin 2 × Fin 9) :=
    fun i => (⟨_,hr (i.val+1)⟩, fun j => ((f j.val (i.val+1)).1,(f j.val (i.val+1)).2.1))
  have hc : Fintype.card (Fin (t+2) × (Fin t → Fin 2 × Fin 9)) <
      Fintype.card (Fin ((t+2)*18^t+1)) := by
    rw [Fintype.card_prod,Fintype.card_fun, Fintype.card_prod]
    simp only [Fintype.card_fin]
    exact Nat.lt_succ_self _
  have aux (i k : Fin ((t+2)*18^t+1)) (h : i.val < k.val) (he : G i = G k) :
      ∀ j ≤ t, (j < t → f j (i.val+1) = f j (k.val+1)) ∧
        (f j (i.val+1)).2.2 = (f j (k.val+1)).2.2 := by
    have ht : R (k.val+1) ⊆ R (i.val+1) := by
      intro j hj
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, mono j.val _ _ (by omega)
        (Finset.mem_filter.mp hj).2⟩
    have heq : R (k.val+1) = R (i.val+1) := by
      apply Finset.eq_of_subset_of_card_le ht
      exact le_of_eq (congrArg (fun z => z.1.val) he)
    intro j hj
    let l : Fin (t+1) := ⟨j,by omega⟩
    have hf : l ∈ R (k.val+1) ↔ l ∈ R (i.val+1) := by rw [heq]
    simp only [R,l,Finset.mem_filter,Finset.mem_univ,true_and] at hf
    refine ⟨?_, Bool.eq_iff_iff.mpr hf.symm⟩
    intro hlt
    have hp := congrFun (congrArg Prod.snd he) (⟨j,hlt⟩ : Fin t)
    dsimp only [G] at hp
    apply Prod.ext
    · have hfst := congrArg Prod.fst hp
      exact hfst
    apply Prod.ext
    · exact congrArg Prod.snd hp
    exact Bool.eq_iff_iff.mpr hf.symm
  obtain ⟨i,k,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt G hc
  have hd : i.val ≠ k.val := fun h => hne (Fin.ext h)
  rcases lt_or_gt_of_ne hd with h|h
  · exact ⟨i.val+1,k.val+1,by omega,by omega,k.isLt,aux i k h he⟩
  · exact ⟨k.val+1,i.val+1,by omega,by omega,i.isLt,aux k i h he.symm⟩

/-- Delete two intervals, retaining every palindrome flag, every width
increment, and hence the exact pattern of first hits. -/
theorem pump (x t : ℕ)
    (wide : 2*((t+2)*18^t+1) ≤ (Nat.digits 8 x).length) :
    ∃ y d : ℕ, 0 < d ∧ ∀ j ≤ t,
      (Nat.digits 8 (step^[j] y)).length + d = (Nat.digits 8 (step^[j] x)).length ∧
      (IsOctalPalindrome (step^[j] y) ↔ IsOctalPalindrome (step^[j] x)) := by
  choose f hf using fun j : ℕ => signature (step^[j] x)
  obtain ⟨a,b,ha,hab,hb,he⟩ := clash t f (fun j => (hf j).1)
  let D := fun w : List ℕ => w.take a ++ (w.drop b).take (w.length-b-b) ++ w.drop (w.length-a)
  have hD : ∀ w, D w = w.take a ++ (w.drop b).take (w.length-b-b) ++ w.drop (w.length-a) :=
    fun w => rfl
  have hw (j : ℕ) : 2*b ≤ (Nat.digits 8 (step^[j] x)).length := by
    induction j with
    | zero => rw [iterate_zero_apply];omega
    | succ j ih =>
      rw [iterate_succ_apply']
      exact ih.trans (width _).1
  let y := Nat.ofDigits 8 (D (Nat.digits 8 x))
  have hi : ∀ j ≤ t, step^[j] y = Nat.ofDigits 8 (D (Nat.digits 8 (step^[j] x))) := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have h : j ≤ t := by omega
      rw [iterate_succ_apply', ih h, iterate_succ_apply']
      exact ((hf j).2 a b ha hab (hw j) D hD).1 ((he j h).1 hj)
  refine ⟨y,2*(b-a),by omega,?_⟩
  intro j hj
  rw [hi j hj]
  refine ⟨?_,((hf j).2 a b ha hab (hw j) D hD).2 (he j hj).2⟩
  rw [canonical hD ha hab (hw j)]
  exact shorter hD hab _ (hw j)

/-- All palindrome and growth flags through time t can be
witnessed within width 2*((t+2)*18^t)+1. -/
theorem smallWitness (t x : ℕ) :
    ∃ y : ℕ, (Nat.digits 8 y).length ≤ 2*((t+2)*18^t)+1 ∧
      (∀ j ≤ t, IsOctalPalindrome (step^[j] y) ↔ IsOctalPalindrome (step^[j] x)) ∧
      (∃ d : ℕ, ∀ j ≤ t, (Nat.digits 8 (step^[j] y)).length + d =
        (Nat.digits 8 (step^[j] x)).length) := by
  suffices hh : ∀ n z : ℕ, (Nat.digits 8 z).length = n →
      ∃ y : ℕ, (Nat.digits 8 y).length ≤ 2*((t+2)*18^t)+1 ∧
        (∀ j ≤ t, IsOctalPalindrome (step^[j] y) ↔ IsOctalPalindrome (step^[j] z)) ∧
        (∃ d : ℕ, ∀ j ≤ t, (Nat.digits 8 (step^[j] y)).length + d =
          (Nat.digits 8 (step^[j] z)).length) from
    hh _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro z hz
    by_cases hw : (Nat.digits 8 z).length ≤ 2*((t+2)*18^t)+1
    · exact ⟨z,hw,fun _ _ => Iff.rfl,0,fun _ _ => rfl⟩
    obtain ⟨v,d,hd,hv⟩ := pump z t (by omega)
    have hzero := (hv 0 (by omega)).1
    rw [iterate_zero_apply,iterate_zero_apply] at hzero
    obtain ⟨y,hy,hp,hg⟩ := ih (Nat.digits 8 v).length (by omega) v rfl
    obtain ⟨e,he⟩ := hg
    refine ⟨y,hy,fun j hj => (hp j hj).trans (hv j hj).2, e+d, ?_⟩
    intro j hj
    rw [← Nat.add_assoc,he j hj,(hv j hj).1]

/-- Peeling one digit off each end of a palindromic output.
P is the place value of the next outside position in the shorter input.
A is the sum of an opposite input pair. h is the inherited adjustment. -/
lemma peel (A c Q Z g h P : ℕ) (hg : g ≤ 1) (hh : h ≤ g) (ha : A ≤ 14)
    (hc : c < 8) (hq : Q+2 ≤ 2*P) (hz : Z < P*8^g)
    (he : A + 8*Q + 8*(P*A) + h + 8*(8*P*h) =
      c + 8*Z + 8*(P*8^g*c)) :
    (if g = 0 then A < 8 else A = 0 ∨ A = 9) ∧
      ∃ j ≤ g, Q+j*(1+P) = Z := by
  have h1 : A+8*h < 8^g*c + 8^g := by
    by_contra! hbad
    nlinarith only [he,hz,hc,Nat.zero_le A,Nat.zero_le Q,Nat.zero_le h,Nat.mul_le_mul_left P hbad]
  have h2 : 8^g*c ≤ A+8*h+1 := by
    by_contra! hbad
    have hut : A+8*h+2 ≤ 8^g*c := by omega
    nlinarith only [he,hq,ha,show h ≤ 1 by omega,Nat.zero_le Z,Nat.zero_le c,Nat.mul_le_mul_left P hut]
  have h3 : (A+h)%8 = c := by omega
  have h4 : (if g = 0 then A < 8 else A = 0 ∨ A = 9) ∧
      ∃ j ≤ g, A+h = c+8*j ∧ A+8*h = 8^g*c+j := by
    interval_cases g
    · simp only [pow_zero,one_mul] at h1 h2 ⊢
      exact ⟨by simp; omega,0,by omega,by omega,by omega⟩
    · simp only [pow_one] at h1 h2 ⊢
      simp only [one_ne_zero, ↓reduceIte]
      by_cases heq : A+h < 8
      · rw [Nat.mod_eq_of_lt heq] at h3
        exact ⟨Or.inl (by omega),0,by omega,by omega,by omega⟩
      · have : A+h = c+8 := by omega
        exact ⟨Or.inr (by omega),1,by omega,by omega,by omega⟩
  obtain ⟨hs,j,hj,h4,h5⟩ := h4
  refine ⟨hs,j,hj,?_⟩
  nlinarith only [he,h4,congrArg (fun z => P*z) h5]

lemma appendOne {R : ℕ → ℕ → Prop} {u v : List ℕ} (h : List.Forall₂ R u v)
    {a b : ℕ} (ha : R a b) : List.Forall₂ R (u ++ [a]) (v ++ [b]) := by
  induction h with
  | nil => exact .cons ha .nil
  | cons h _ ih => exact .cons h ih

lemma frame (a b : ℕ) (u : List ℕ) :
    Nat.ofDigits 8 (a :: (u ++ [b])) = a + 8*(Nat.ofDigits 8 u + 8^u.length*b) := by
  rw [Nat.ofDigits_cons,Nat.ofDigits_append,Nat.ofDigits_singleton]

lemma pairsCore (w z : List ℕ) (g h : ℕ) (hg : g ≤ 1) (hh : h ≤ g)
    (hw : ∀ i ∈ w, i < 8) (hz : ∀ i ∈ z, i < 8)
    (hl : z.length = w.length + g) (hp : z.Palindrome)
    (he : Nat.ofDigits 8 w + Nat.ofDigits 8 w.reverse + h*(1+8^w.length) =
      Nat.ofDigits 8 z) :
    List.Forall₂ (fun a b : ℕ => if g = 0 then a+b < 8 else a+b = 0 ∨ a+b = 9)
      w w.reverse := by
  induction w using List.bidirectionalRecOn generalizing z h with
  | H0 => exact .nil
  | H1 a =>
    have ha := hw a (by simp)
    rw [List.reverse_singleton,Nat.ofDigits_singleton,List.length_singleton,pow_one] at he
    rw [List.reverse_singleton]
    refine List.Forall₂.cons ?_ .nil
    interval_cases g
    · obtain ⟨c,rfl⟩ := List.length_eq_one_iff.mp (by simpa using hl)
      rw [Nat.ofDigits_singleton] at he
      have := hz c (by simp)
      simp only [↓reduceIte]
      omega
    · obtain ⟨c,d,rfl⟩ := List.length_eq_two.mp (by simpa using hl)
      have hd : c = d := by have := hp.reverse_eq; simp at this;omega
      rw [Nat.ofDigits_cons,Nat.ofDigits_singleton] at he
      norm_num
      omega
  | Hn a w b ih =>
    cases hp with
    | nil => simp at hl; omega
    | singleton c => simp at hl; omega
    | @cons_concat c z hp =>
      simp only [List.length_cons,List.length_append] at hl
      have heq : z.length = w.length + g := by omega
      have ha := hw a (by simp)
      have hb := hw b (by simp)
      have hc := hz c (by simp)
      have hw' : ∀ i ∈ w, i < 8 := fun i hi => hw i (by simp [hi])
      have hz' : ∀ i ∈ z, i < 8 := fun i hi => hz i (by simp [hi])
      have hq := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 8) hw'
      have hq' := Nat.ofDigits_lt_base_pow_length (b := 8) (l := w.reverse) (by decide)
        (fun i hi => hw' i (List.mem_reverse.mp hi))
      rw [List.length_reverse] at hq'
      have hzt := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 8) hz'
      rw [heq,pow_add] at hzt
      have hr : (a :: (w ++ [b])).reverse = b :: (w.reverse ++ [a]) := by simp
      rw [hr] at he ⊢
      rw [frame,frame,frame,List.length_reverse,List.length_cons,List.length_append,
        List.length_singleton,heq,pow_succ,pow_succ,pow_add] at he
      obtain ⟨ho,j,hj,hje⟩ := peel (a+b) c (Nat.ofDigits 8 w + Nat.ofDigits 8 w.reverse)
        (Nat.ofDigits 8 z) g h (8^w.length) hg hh (by omega) hc
        (by omega) hzt (by linarith only [he])
      refine .cons ho (appendOne (ih z j hj hw' hz' heq hp hje) ?_)
      rw [Nat.add_comm b a]
      exact ho

lemma zipped {P : ℕ → Prop} {u v : List ℕ}
    (h : List.Forall₂ (fun a b => P (a+b)) u v) :
    ∀ d ∈ u.zipWith (· + ·) v, P d := by
  induction h with
  | nil => simp
  | cons h _ ih => simpa only [List.zipWith_cons_cons,List.forall_mem_cons] using And.intro h ih

lemma symSum (u : List ℕ) :
    (u.zipWith (· + ·) u.reverse).reverse = u.zipWith (· + ·) u.reverse := by
  rw [List.reverse_zipWith (by simp),List.reverse_reverse,List.zipWith_comm]
  congr 1
  funext a b
  exact Nat.add_comm _ _

lemma endpoints (u : List ℕ) (hu : ∀ a l, u.reverse = a::l → a ≠ 0) :
    ∀ a l, u.zipWith (· + ·) u.reverse = a::l → a ≠ 0 := by
  intro a l h
  obtain ⟨i,p,j,q,_,hj,rfl,_⟩ := List.zipWith_eq_cons_iff.mp h
  have := hu j q hj
  omega

lemma rawPal (v : List ℕ) (hv : v.reverse = v)
    (hu : ∀ a l, v = a::l → a ≠ 0) (hd : ∀ d ∈ v, d < 8) :
    IsOctalPalindrome (Nat.ofDigits 8 v) ∧ (Nat.digits 8 (Nat.ofDigits 8 v)).length = v.length := by
  have he : Nat.digits 8 (Nat.ofDigits 8 v) = v := by
    refine Nat.digits_ofDigits 8 (by decide) _ hd ?_
    intro hn
    obtain ⟨a,l,h⟩ := List.exists_cons_of_ne_nil hn
    have hh := hu a l h
    have hv' := List.reverse_eq_cons_iff.mp (hv.trans h)
    revert hn
    rw [hv']
    intro hn
    simpa using hh
  unfold IsOctalPalindrome
  rw [he]
  exact ⟨hv,rfl⟩

lemma highScale (w : List ℕ) (hw : ∀ d ∈ w, d = 0 ∨ d = 9) :
    Nat.ofDigits 8 w = 9 * Nat.ofDigits 8 (w.map (· / 9)) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    obtain ⟨h,hw⟩ := List.forall_mem_cons.mp hw
    rw [List.map_cons,Nat.ofDigits_cons, Nat.ofDigits_cons, ih hw]
    rcases h with rfl|rfl <;> omega

lemma smallZip {u v : List ℕ} (hu : ∀ a ∈ u, a ≤ 1) (hv : ∀ b ∈ v, b ≤ 1) :
    ∀ d ∈ u.zipWith (· + ·) v, d < 8 := by
  induction u generalizing v with
  | nil => simp
  | cons a u ih =>
    cases v with
    | nil => simp
    | cons b v =>
      obtain ⟨ha,hu⟩ := List.forall_mem_cons.mp hu
      obtain ⟨hb,hv⟩ := List.forall_mem_cons.mp hv
      rw [List.zipWith_cons_cons,List.forall_mem_cons]
      exact ⟨by omega, ih hu hv⟩

lemma highPal (w : List ℕ) (hne : w ≠ []) (hs : w.reverse = w)
    (hu : ∀ a l, w = a::l → a ≠ 0) (hw : ∀ d ∈ w, d = 0 ∨ d = 9) :
    IsOctalPalindrome (Nat.ofDigits 8 w) ∧ (Nat.digits 8 (Nat.ofDigits 8 w)).length = w.length+1 := by
  let v := w.map (· / 9)
  have he : v.reverse = v := by unfold v;rw [← List.map_reverse,hs]
  let s := 0::v
  have hr : s.reverse = v ++ [0] := by simp [s,he]
  have hl : ∀ a l, s.reverse = a::l → a ≠ 0 := by
    intro a l h
    rw [hr] at h
    obtain ⟨i,t,ht⟩ := List.exists_cons_of_ne_nil hne
    have hi := hu i t ht
    have hj := hw i (by simp [ht])
    have hv : v = i/9 :: t.map (· / 9) := by simp [v,ht]
    rw [hv,List.cons_append] at h
    have := (List.cons.inj h).1
    omega
  have hsmall : ∀ a ∈ s, a ≤ 1 := by
    intro a ha
    rw [List.mem_cons] at ha
    rcases ha with rfl|ha
    · decide
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp ha
    have := hw d hd
    omega
  have hv := rawPal _ (symSum s) (endpoints _ hl)
    (smallZip hsmall (fun _ h => hsmall _ (List.mem_reverse.mp h)))
  have ht : Nat.ofDigits 8 w = Nat.ofDigits 8 (s.zipWith (· + ·) s.reverse) := by
    rw [← Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (by simp),hr,
      Nat.ofDigits_append_zero, highScale w hw]
    change 9*Nat.ofDigits 8 v = Nat.ofDigits 8 (0::v) + Nat.ofDigits 8 v
    rw [Nat.ofDigits_cons]
    omega
  rw [ht]
  simpa only [List.length_zipWith,List.length_reverse,min_self,s,List.length_cons,v,List.length_map] using hv


/-- The two possible ways of producing a palindrome by one addition. -/
theorem terminal (x : ℕ) :
    let w := Nat.digits 8 x
    let v := w.zipWith (· + ·) w.reverse
    (IsOctalPalindrome (step x) ∧ (Nat.digits 8 (step x)).length = w.length ↔
      ∀ d ∈ v, d < 8) ∧
    (IsOctalPalindrome (step x) ∧ (Nat.digits 8 (step x)).length ≠ w.length ↔
      x ≠ 0 ∧ ∀ d ∈ v, d = 0 ∨ d = 9) := by
  intro w v
  let z := Nat.digits 8 (step x)
  have hl : v.length = w.length := by simp [v]
  have hw : ∀ i ∈ w, i < 8 := fun _ h => Nat.digits_lt_base (by decide) h
  have hz : ∀ i ∈ z, i < 8 := fun _ h => Nat.digits_lt_base (by decide) h
  have he : Nat.ofDigits 8 w + Nat.ofDigits 8 w.reverse + 0 = Nat.ofDigits 8 z := by
    unfold z w
    rw [Nat.ofDigits_digits,Nat.ofDigits_digits]
    rfl
  have hv : Nat.ofDigits 8 v = step x := by
    unfold v w
    rw [← Nat.ofDigits_add_ofDigits_eq_ofDigits_zipWith_of_length_eq (by simp),Nat.ofDigits_digits]
    rfl
  have hu : ∀ a l, v = a::l → a ≠ 0 := by
    apply endpoints
    intro a l h
    have hn : x ≠ 0 := by intro hh; simp [w,hh] at h
    have hlast : ∀ hi, w.getLast hi ≠ 0 := fun _ => Nat.getLast_digit_ne_zero 8 hn
    rw [List.reverse_eq_cons_iff.mp h] at hlast
    simpa using hlast
  have aux (g : ℕ) (hg : g ≤ 1) (hp : IsOctalPalindrome (step x))
      (hs : z.length = w.length + g) :
      ∀ d ∈ v, if g = 0 then d < 8 else d = 0 ∨ d = 9 := by
    exact zipped (P := fun d => if g = 0 then d < 8 else d = 0 ∨ d = 9)
      (pairsCore w z g 0 hg (Nat.zero_le _) hw hz hs (List.Palindrome.of_reverse_eq hp)
        (by rwa [zero_mul]))
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨hp,hs⟩
    exact aux 0 (by decide) hp hs
  · intro hd
    have h := rawPal v (symSum w) hu hd
    rwa [hv,hl] at h
  · rintro ⟨hp,hn⟩
    have hne : x ≠ 0 := by intro hx; simp [hx,step,w] at hn
    have h := width x
    have hs : z.length = w.length+1 := by unfold w at hn; unfold z w; omega
    exact ⟨hne,aux 1 (by decide) hp hs⟩
  · rintro ⟨hx,hd⟩
    have hne : v ≠ [] := by
      intro h
      rw [h,List.length_nil] at hl
      have hh : w = [] := List.length_eq_zero_iff.mp hl.symm
      have ha : Nat.ofDigits 8 w = x := Nat.ofDigits_digits _ _
      rw [hh,Nat.ofDigits_nil] at ha
      exact hx ha.symm
    have h := highPal v hne (symSum w) hu hd
    rw [hv,hl] at h
    exact ⟨h.1,by omega⟩

lemma octal (r n : ℕ) (hn : n < 8^r) :
    Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
      (fun _ f x => if x = 0 then [] else (x%8)::f (x/8)) r n = Nat.digits 8 n := by
  induction r generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this]
  | succ r ih =>
    rw [pow_succ] at hn
    by_cases h : n = 0
    · simp [h]
    · have hp : n / 8 < 8^r := (Nat.div_lt_iff_lt_mul (by decide : 0 < 8)).mpr hn
      rw [Nat.digits_def' (by decide : 1 < 8) (by omega : 0 < n)]
      dsimp only
      rw [if_neg h, ih (n/8) hp]

lemma recover {run : ℕ → ℕ} (h0 : run 0 = 0)
    (correct : ∀ x, run x ≠ 0 → run x = step x ∧ ¬ IsOctalPalindrome x)
    {t x : ℕ} (h : run^[t] x ≠ 0) :
    run^[t] x = step^[t] x ∧ ∀ j < t, ¬ IsOctalPalindrome (step^[j] x) := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [iterate_succ_apply] at h
    have hu : run x ≠ 0 := by
      intro hx
      rw [hx, iterate_fixed h0] at h
      contradiction
    obtain ⟨he,hx⟩ := correct x hu
    obtain ⟨ha,hb⟩ := ih h
    rw [he] at ha hb
    refine ⟨by rw [iterate_succ_apply, he, iterate_succ_apply, ha], ?_⟩
    rintro (_|j) hj
    · exact hx
    · rw [iterate_succ_apply]
      exact hb j (by omega)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem first_187 :
    IsOctalPalindrome (step^[187] 48382320047032) ∧
    ∀ j < 187, ¬ IsOctalPalindrome (step^[j] 48382320047032) := by
  let d := Nat.rec (motive := fun _ => ℕ → List ℕ) (fun _ => [])
    (fun _ f x => if x = 0 then [] else (x%8)::f (x/8)) 128
  let run := fun x : ℕ => if x < 8^128 then
    if (d x).reverse == d x then 0 else x + Nat.ofDigits 8 (d x).reverse
    else 0
  have hd : ∀ x, x < 8^128 → d x = Nat.digits 8 x := fun x hx => octal 128 x hx
  have hc : ∀ x, run x ≠ 0 → run x = step x ∧ ¬ IsOctalPalindrome x := by
    intro x h
    dsimp only [run] at h ⊢
    split at h
    · next hx =>
      rw [if_pos hx]
      rw [hd x hx] at h ⊢
      split at h
      · contradiction
      · next hp =>
        rw [if_neg hp]
        exact ⟨rfl, fun hh => hp (beq_iff_eq.mpr hh)⟩
    · contradiction
  let y := run^[187] 48382320047032
  have h : y ≠ 0 ∧ y < 8^128 ∧ (d y).reverse == d y := by decide +kernel
  obtain ⟨he,hj⟩ := recover (run := run) (by decide +kernel) hc (t := 187)
    (x := 48382320047032) h.1
  refine ⟨?_, hj⟩
  rw [← he]
  change IsOctalPalindrome y
  unfold IsOctalPalindrome
  rw [← hd _ h.2.1]
  exact beq_iff_eq.mp h.2.2


lemma suffix {x s : ℕ} (hit : IsOctalPalindrome (step^[s] x))
    (early : ∀ j < s, ¬ IsOctalPalindrome (step^[j] x)) (t : ℕ) (ht : t ≤ s) :
    ∃ y : ℕ, IsOctalPalindrome (step^[t] y) ∧
      ∀ j < t, ¬ IsOctalPalindrome (step^[j] y) := by
  refine ⟨step^[s-t] x,?_,?_⟩
  · rw [← iterate_add_apply,show t+(s-t)=s by omega]
    exact hit
  · intro j hj
    rw [← iterate_add_apply]
    exact early _ (by omega)

theorem every_delay (t : ℕ) (ht : t ≤ 187) :
    ∃ y : ℕ, IsOctalPalindrome (step^[t] y) ∧
      ∀ j < t, ¬ IsOctalPalindrome (step^[j] y) :=
  suffix first_187.1 first_187.2 t ht

/-- At sufficiently late dyadic horizons, a candidate surviving up to
the last addition within the finite width bound has at least one pair
of opposite digits summing to eight or more. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let t := 2^k
    let W := 2*((t+2)*18^t)+1
    ∀ x : ℕ, x < 8^W → (∀ j < t, ¬ IsOctalPalindrome (step^[j] x)) →
      let w := Nat.digits 8 (step^[t-1] x)
      ∃ d ∈ w.zipWith (· + ·) w.reverse, 8 ≤ d

/-- The other obstruction at the same finite tests: there is at least
one opposite digit sum outside the two-element alphabet zero and nine. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k ≥ K,
    let t := 2^k
    let W := 2*((t+2)*18^t)+1
    ∀ x : ℕ, x < 8^W → (∀ j < t, ¬ IsOctalPalindrome (step^[j] x)) →
      let w := Nat.digits 8 (step^[t-1] x)
      ∃ d ∈ w.zipWith (· + ·) w.reverse, d ≠ 0 ∧ d ≠ 9

lemma final_add (t x : ℕ) (ht : 0 < t) :
    step^[t] x = step (step^[t-1] x) := by
  cases t with
  | zero => omega
  | succ t => exact iterate_succ_apply' step t x

/-- A uniform time bound would imply both finite-test conditions. -/
theorem necessary (B : ℕ)
    (hb : ∀ n : ℕ, (∃ t : ℕ, IsOctalPalindrome (step^[t] n)) →
      ∃ t ≤ B, IsOctalPalindrome (step^[t] n)) :
    187 ≤ B ∧ H1 ∧ H2 := by
  have last (k : ℕ) (hk : k ≥ B) (x : ℕ)
      (hx : ∀ j < 2^k, ¬ IsOctalPalindrome (step^[j] x)) :
      ¬ IsOctalPalindrome (step (step^[2^k-1] x)) := by
    intro hp
    rw [← final_add _ _ (by positivity)] at hp
    obtain ⟨j,hj,h⟩ := hb x ⟨_,hp⟩
    exact hx j (lt_of_le_of_lt (hj.trans hk) (Nat.lt_two_pow_self)) h
  refine ⟨?_,⟨B,?_⟩,⟨B,?_⟩⟩
  · obtain ⟨j,hj,h⟩ := hb 48382320047032 ⟨_,first_187.1⟩
    exact (le_of_not_gt (fun hl => first_187.2 j hl h)).trans hj
  · intro k hk t W x _ hx w
    by_contra! h
    exact last k hk x hx ((terminal _).1.mpr h).1
  · intro k hk t W x _ hx w
    by_contra! h
    have hn : step^[t-1] x ≠ 0 := by
      intro he
      apply hx (t-1) (Nat.sub_lt (by unfold t; positivity) (by decide))
      rw [he]
      rfl
    refine last k hk x hx ((terminal _).2.mpr ⟨hn,?_⟩).1
    intro d hd
    by_cases hz : d = 0
    · exact Or.inl hz
    · exact Or.inr (h d hd hz)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306599.main := by
  classical
  rintro ⟨a,ha⟩ ⟨b,hb⟩
  let k := max a b
  let t : ℕ := 2^k
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t-1,?_⟩
  intro x hx
  by_cases h : Nat.find hx ≤ t-1
  · exact ⟨_,h,Nat.find_spec hx⟩
  obtain ⟨z,hz,he⟩ := suffix (Nat.find_spec hx)
    (fun _ hj => Nat.find_min hx hj) t (by omega)
  obtain ⟨y,hl,hp,_⟩ := smallWitness t z
  have hy : y < 8^(2*((t+2)*18^t)+1) :=
    (Nat.digits_length_le_iff (by decide : 1 < 8) _).mp hl
  have hs : ∀ j < t, ¬ IsOctalPalindrome (step^[j] y) :=
    fun j hj hh => he j hj ((hp j hj.le).mp hh)
  have hu := (hp t le_rfl).mpr hz
  rw [final_add t y ht] at hu
  let n := step^[t-1] y
  by_cases hc : (Nat.digits 8 (step n)).length = (Nat.digits 8 n).length
  · obtain ⟨d,hd,hle⟩ := ha k (le_max_left a b) y hy hs
    exact False.elim ((not_lt_of_ge hle) ((terminal n).1.mp ⟨hu,hc⟩ d hd))
  · obtain ⟨d,hd,h0,h9⟩ := hb k (le_max_right a b) y hy hs
    exact False.elim (((terminal n).2.mp ⟨hu,hc⟩).2 d hd |>.elim h0 h9)

end OMA.R_oeis_a306599_R1
