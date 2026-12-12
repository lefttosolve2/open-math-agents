import OMAStatements.S_mo_469975
import Mathlib

-- Problem: mo-469975
-- Upstream: https://mathoverflow.net/questions/469975
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_469975
open OMA.S_mo_469975 Finset

lemma bounds (A : Finset ℕ) :
    A.card ≤ (threeAPSet A).card ∧ (threeAPSet A).card ≤ A.card ^ 2 ∧
    Even ((threeAPSet A).card - A.card) := by
  let T := threeAPSet A
  let p := fun t : ℕ × ℕ × ℕ => t.1 = t.2.1
  let r := fun t : ℕ × ℕ × ℕ => t.1 < t.2.1
  let B := T.filter (fun t => ¬ p t)
  have d : (T.filter p).card = A.card := by
    apply card_nbij' Prod.fst (fun x => (x,x,x))
    all_goals simp [Set.MapsTo, Set.LeftInvOn, Set.RightInvOn, T, p, threeAPSet] <;> grind
  have e : (B.filter r).card = (B.filter (fun t => ¬ r t)).card := by
    apply card_nbij' (fun t => (t.2.2,t.2.1,t.1)) (fun t => (t.2.2,t.2.1,t.1))
    all_goals simp [Set.MapsTo, Set.RightInvOn, Set.LeftInvOn, B,T,p,r,threeAPSet] <;> grind
  have h : A.card + ((B.filter r).card + (B.filter r).card) = T.card := by
    have u := card_filter_add_card_filter_not (s := B) r
    rw [← e] at u
    rw [← d, u]
    exact card_filter_add_card_filter_not p
  change A.card ≤ T.card ∧ T.card ≤ A.card ^ 2 ∧ Even (T.card - A.card)
  refine ⟨by omega, ?_, (B.filter r).card, by omega⟩
  rw [sq, ← card_product]
  apply card_le_card_of_injOn (fun t => (t.1,t.2.1))
  all_goals simp [Set.MapsTo, Set.InjOn,T,threeAPSet]; grind

lemma compress (a q X : ℕ) (hq : 0 < q) :
    (threeAPSet (primesInAP a q X)).card = (threeAPSet (compressedPrimes a q X)).card ∧
    additiveEnergy (primesInAP a q X) = additiveEnergy (compressedPrimes a q X) := by
  let f := fun m => q*m + a%q
  let g := fun x => x/q
  let P := primesInAP a q X
  let C := compressedPrimes a q X
  have fg (x) (hx : x ∈ P) : f (g x) = x := by
    unfold f g
    rw [← (mem_filter.mp hx).2.2, Nat.div_add_mod]
  have fc (x) (hx : x ∈ C) : f x ∈ P := (mem_filter.mp hx).2
  have gc (x) (hx : x ∈ P) : g x ∈ C := by
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le ((Nat.div_le_self x q).trans
      (mem_Icc.mp (mem_filter.mp hx).1).2)), ?_⟩
    change f (g x) ∈ P
    rwa [fg x hx]
  have gf (x) : g (f x) = x := by
    simp [g,f,Nat.mul_add_div hq, Nat.div_eq_of_lt (Nat.mod_lt a hq)]
  have eq (x y z w) : f x + f y = f z + f w ↔ x+y=z+w := by
    simp only [f, add_add_add_comm (q*x) (a%q), add_add_add_comm (q*z) (a%q),
      add_left_inj, ← Nat.mul_add, mul_right_inj' hq.ne']
  change (threeAPSet P).card = (threeAPSet C).card ∧ additiveEnergy P = additiveEnergy C
  have rev (x y z w) (hx : x ∈ P) (hy : y ∈ P) (hz : z ∈ P) (hw : w ∈ P)
      (he : x+y=z+w) : g x + g y = g z + g w := by
    apply (eq ..).mp
    rwa [fg x hx, fg y hy, fg z hz, fg w hw]
  constructor
  · apply card_nbij' (fun t => (g t.1,g t.2.1,g t.2.2)) (fun t => (f t.1,f t.2.1,f t.2.2))
    all_goals simp [Set.MapsTo, Set.RightInvOn, Set.LeftInvOn, threeAPSet,two_mul,eq,gf] <;>
      grind
  · unfold additiveEnergy
    apply card_nbij' (fun t => (g t.1,g t.2.1,g t.2.2.1,g t.2.2.2))
      (fun t => (f t.1,f t.2.1,f t.2.2.1,f t.2.2.2))
    all_goals simp [Set.MapsTo, Set.RightInvOn, Set.LeftInvOn,eq,gf] <;>
      grind

lemma castEq {N x y : ℕ} (hx : x < N) (hy : y < N) :
    (x : ZMod N) = y ↔ x = y := by
  constructor
  · intro h
    simpa only [ZMod.val_natCast_of_lt hx, ZMod.val_natCast_of_lt hy] using congrArg ZMod.val h
  · exact fun h => congrArg Nat.cast h

lemma counts (N : ℕ) [NeZero N] (A : Finset ℕ) (h : ∀ x ∈ A, 2 * x < N) :
    ((threeAPSet A).card : ℤ) = ∑ y ∈ A, sumConv N A (2 * (y : ZMod N)) ∧
    (additiveEnergy A : ℤ) = ∑ s : ZMod N, (sumConv N A s) ^ 2 := by
  have sm (x y) (hx : x ∈ A) (hy : y ∈ A) : x+y < N := by
    have := h x hx
    have := h y hy
    omega
  let F := fun s : ZMod N => (A ×ˢ A).filter (fun p => ((p.1+p.2 : ℕ) : ZMod N) = s)
  constructor
  · have u : (threeAPSet A).card = ∑ y ∈ A, (F (2 * y)).card := by
      have b := sum_card_fiberwise_eq_card_filter (threeAPSet A) A (fun t => t.2.1)
      rw [filter_true_of_mem (by simp [threeAPSet]; grind)] at b
      rw [← b]
      apply sum_congr rfl
      intro y hy
      apply card_nbij' (fun t => (t.1,t.2.2)) (fun p => (p.1,y,p.2))
      · rintro ⟨x,m,z⟩ ht
        simp only [mem_coe,threeAPSet,F,mem_filter,mem_product] at ht ⊢
        obtain ⟨⟨⟨hx,hm,hz⟩,he⟩,rfl⟩ := ht
        exact ⟨⟨hx,hz⟩,by rw [he,Nat.cast_mul,Nat.cast_ofNat]⟩
      · rintro ⟨x,z⟩ ht
        simp only [mem_coe,threeAPSet,F,mem_filter,mem_product] at ht ⊢
        obtain ⟨⟨hx,hz⟩,he⟩ := ht
        refine ⟨⟨⟨hx,hy,hz⟩,(castEq (sm x z hx hz) (h y hy)).mp ?_⟩,trivial⟩
        rwa [Nat.cast_mul,Nat.cast_ofNat]
      · simp [Set.LeftInvOn,threeAPSet]; grind
      · exact fun _ _ => rfl
    simpa [sumConv,F] using congrArg (Nat.cast : ℕ → ℤ) u
  · let E := (A ×ˢ A ×ˢ A ×ˢ A).filter (fun t => t.1 + t.2.1 = t.2.2.1 + t.2.2.2)
    have u : E.card = ∑ s : ZMod N, (F s).card ^ 2 := by
      have b := sum_card_fiberwise_eq_card_filter E univ (fun t => ((t.1+t.2.1 : ℕ) : ZMod N))
      simp only [mem_univ, filter_true] at b
      rw [← b]
      apply sum_congr rfl
      intro s _
      rw [sq, ← card_product]
      apply card_nbij' (fun t => ((t.1,t.2.1),t.2.2)) (fun p => (p.1.1,p.1.2,p.2))
      · rintro ⟨x,y,z,w⟩ ht
        simp only [mem_coe,E,F,mem_product,mem_filter] at ht ⊢
        obtain ⟨⟨⟨hx,hy,hz,hw⟩,he⟩,hs⟩ := ht
        exact ⟨⟨⟨hx,hy⟩,hs⟩,⟨hz,hw⟩,by rwa [← he]⟩
      · rintro ⟨⟨x,y⟩,z,w⟩ ht
        simp only [mem_coe,E,F,mem_product,mem_filter] at ht ⊢
        obtain ⟨⟨⟨hx,hy⟩,h1⟩,⟨⟨hz,hw⟩,h2⟩⟩ := ht
        exact ⟨⟨⟨hx,hy,hz,hw⟩,(castEq (sm x y hx hy) (sm z w hz hw)).mp
          (h1.trans h2.symm)⟩,h1⟩
      · exact fun _ _ => rfl
      · exact fun _ _ => rfl
    simpa [sumConv,F,additiveEnergy,E] using congrArg (Nat.cast : ℕ → ℤ) u

end OMA.Aux_mo_469975

open OMA.S_mo_469975 OMA.Aux_mo_469975 Finset

theorem OMA.solution : type_of% @OMA.S_mo_469975.main := by
  refine ⟨⟨bounds, ?_⟩, compress, counts, ?_⟩
  · intro a q X x y z ht hxy
    simp only [threeAPSet,primesInAP,mem_filter,mem_product] at ht
    obtain ⟨⟨⟨_,px,ex⟩,⟨_,py,ey⟩,_⟩,he⟩ := ht
    have d : q ∣ y-x := (Nat.modEq_iff_dvd' hxy).mp (ex.trans ey.symm)
    refine ⟨d, by rwa [show z-y = y-x by omega], fun hx => Nat.lcm_dvd ?_ d⟩
    have := px.eq_two_or_odd
    have := py.eq_two_or_odd
    omega
  · intro N inst A h
    obtain ⟨u,v⟩ := counts N A h
    rw [u,v]
    let f := fun y : ℕ => 2 * (y : ZMod N)
    have inj : Set.InjOn f ↑A := by
      intro x hx y hy he
      have e : 2*x = 2*y := (castEq (h x hx) (h y hy)).mp (by
        simpa only [Nat.cast_mul,Nat.cast_ofNat] using he)
      omega
    have b : ∑ y ∈ A, (sumConv N A (f y)) ^ 2 ≤ ∑ s : ZMod N, (sumConv N A s) ^ 2 := by
      rw [← sum_image (f := fun s => (sumConv N A s)^2) inj]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
    exact le_trans (sq_sum_le_card_mul_sum_sq (s := A) (f := fun y => sumConv N A (f y)))
      (mul_le_mul_of_nonneg_left b (by positivity))
