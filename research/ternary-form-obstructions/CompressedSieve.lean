import ObstructionPrimes

open Finset
namespace TernaryObstructions

/-- Along an affine progression of length L, a prime not dividing its step
contributes at most two residue classes per period of length p. -/
theorem progression_cap {n a d L p : ℕ} (hp : p.Prime) (unit : ¬p∣d) (five : ¬p∣125) :
    ((univ : Finset (Fin L)).filter fun i => n ≡ 125*(a+d*i.val)^2 [MOD p]).card ≤
      2*(L/p+1) := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  let hit (i : Fin L) := n ≡ 125*(a+d*i.val)^2 [MOD p]
  let S := univ.filter hit
  change S.card ≤ _
  by_cases empty : S.Nonempty
  · obtain ⟨b,hb⟩ := empty
    let x (i : Fin L) : ZMod p := a+(d : ZMod p)*i.val
    have val (i : Fin L) (hi : i∈S) : (n : ZMod p)=125*(x i)^2 := by
      have h : hit i := (mem_filter.mp hi).2
      simpa only [x,Nat.cast_mul,Nat.cast_add,Nat.cast_pow,Nat.cast_ofNat] using
        (ZMod.natCast_eq_natCast_iff ..).mpr h
    have max2 (i : Fin L) (hi : i∈S) : x i=x b ∨ x i= -x b := by
      have nz : (125 : ZMod p)≠0 := by
        exact_mod_cast (show ((125 : ℕ) : ZMod p)≠0 from fun h => five ((ZMod.natCast_eq_zero_iff ..).mp h))
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (mul_left_cancel₀ nz ((val i hi).symm.trans (val b hb)))
    let code (i : ↥S) : Bool × Fin (L/p+1) :=
      (decide (x i.val=x b),⟨i.val.val/p,Nat.lt_succ_of_le (Nat.div_le_div_right i.val.isLt.le)⟩)
    have inject : Function.Injective code := by
      intro i j eq
      have bit : decide (x i.val=x b) = decide (x j.val=x b) := congrArg Prod.fst eq
      have quot : i.val.val/p=j.val.val/p := congrArg (fun e => (e.2 : ℕ)) eq
      have xe : x i.val=x j.val := by
        rcases max2 i i.2 with hi|hi <;> rcases max2 j j.2 with hj|hj <;> simp_all
      have u : (d : ZMod p)≠0 := fun h => unit ((ZMod.natCast_eq_zero_iff ..).mp h)
      have e := (ZMod.natCast_eq_natCast_iff ..).mp
        (mul_left_cancel₀ u (add_left_cancel xe : (d : ZMod p)*i.val.val=d*j.val.val))
      apply Subtype.ext
      apply Fin.ext
      change i.val.val%p=j.val.val%p at e
      have h := Nat.mod_add_div i.val.val p
      have h' := Nat.mod_add_div j.val.val p
      rw [e,quot] at h
      omega
    simpa [Fintype.card_prod] using Fintype.card_le_of_injective code inject
  · simp [Finset.not_nonempty_iff_eq_empty.mp empty]

private theorem div_cap (L s : ℕ) : 2*s*(L/(2*s+1)) ≤ L :=
  (Nat.mul_le_mul_right (L/(2*s+1)) (Nat.le_succ _)).trans (Nat.mul_div_le L _)

private theorem not_five {p : ℕ} (hp : p.Prime) (inert : p%4=3) : ¬p∣125 := by
  intro h
  have h' := hp.dvd_of_dvd_pow (show p∣5^3 from h)
  have := Nat.prime_five.eq_one_or_self_of_dvd p h'
  omega

/-- If all L trial residuals are within range, the obstruction primes must pay
two incidences each. A prime larger than L can only contribute its two roots. -/
theorem interval_incidence {n : ℕ} {P : Finset ℕ} (h : DoublyObstructs n P) (M L : ℕ)
    (huge : 125*(radius (P.filter (fun p => p≤M)).card+2*primorial M*L)^2≤n) :
    2*L ≤ 2*P.card + 2*∑ p∈P.filter (fun p => M<p ∧ p≤L), L/p := by
  classical
  let Q := P.filter fun p => p≤M
  obtain ⟨a,le,odd,avoids⟩ := avoid n Q (fun p hp => h.1 p (mem_filter.mp hp).1)
  let d := 2*primorial M
  let z (i : Fin L) := a+d*i.val
  let hit (i : Fin L) (p : ℕ) := n ≡ 125*(z i)^2 [MOD p]
  have fit (i : Fin L) : 125*(z i)^2 ≤ n := by
    apply le_trans _ huge
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    exact Nat.add_le_add le (Nat.mul_le_mul_left _ i.isLt.le)
  have low (i : Fin L) (hi : i∈(univ : Finset (Fin L))) : 2≤(P.bipartiteAbove hit i).card := by
    have oz : Odd (z i) := by
      obtain ⟨c,hc⟩ := odd
      exact ⟨c+primorial M*i.val,by dsimp [z,d];rw [hc];ring⟩
    obtain ⟨p,hp,q,hq,ne,op,oq⟩ := h.2 _ oz (fit i)
    have mem (p : ℕ) (hp : p∈P) (op : Odd (padicValNat p (n-125*(z i)^2))) :
        p∈P.bipartiteAbove hit i := by
      refine mem_filter.mpr ⟨hp,((Nat.modEq_iff_dvd' (fit i)).mpr ?_).symm⟩
      by_contra miss
      simp [padicValNat.eq_zero_of_not_dvd miss] at op
    exact one_lt_card.mpr ⟨p,mem p hp op,q,mem q hq oq,ne⟩
  have upper (p : ℕ) (hp : p∈P) : (univ.bipartiteBelow hit p).card ≤
      2 + (if M<p ∧ p≤L then 2*(L/p) else 0) := by
    obtain ⟨pr,inert⟩ := h.1 p hp
    by_cases elim : p≤M
    · have empty : univ.bipartiteBelow hit p = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro i hi
        have step : p∣d := dvd_mul_of_dvd_right (pr.dvd_primorial_iff.mpr elim) 2
        have eq : z i ≡ a [MOD p] := by
          simpa only [Nat.add_zero] using
            (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left step i.val)).add_left a
        have here : n ≡ 125*(z i)^2 [MOD p] := (mem_filter.mp hi).2
        exact avoids p (mem_filter.mpr ⟨hp,elim⟩) (here.trans ((eq.pow 2).mul_left 125))
      simp [empty,show ¬M<p by omega]
    · have unit : ¬p∣d := by
        intro dd
        rcases pr.dvd_mul.mp dd with dd|dd
        · have := Nat.prime_two.eq_one_or_self_of_dvd p dd;omega
        · exact elim (pr.dvd_primorial_iff.mp dd)
      have count : (univ.bipartiteBelow hit p).card ≤ 2*(L/p+1) :=
        progression_cap pr unit (not_five pr inert)
      by_cases early : p≤L
      · rw [if_pos ⟨by omega,early⟩]; omega
      · rw [if_neg (fun hh => early hh.2),Nat.add_zero]
        simpa [Nat.div_eq_of_lt (by omega : L < p)] using count
  calc 2*L = ∑ _i : Fin L, (2:ℕ) := by simp [Nat.mul_comm]
       _ ≤ ∑ i : Fin L, (P.bipartiteAbove hit i).card := sum_le_sum low
       _ = ∑ p∈P, (univ.bipartiteBelow hit p).card := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow ..
       _ ≤ ∑ p∈P, (2 + if M<p ∧ p≤L then 2*(L/p) else 0) := sum_le_sum upper
       _ = _ := by
         rw [sum_add_distrib,←sum_filter,sum_const,nsmul_eq_mul,Finset.mul_sum]
         simp only [Nat.cast_id];omega

/-- Only primes up to the trial count affect the cutoff. If s of the selected
primes are this small, a progression clearing primes through 2s+1 suffices. -/
theorem adaptive_size {n : ℕ} {P : Finset ℕ} (h : DoublyObstructs n P) :
    let L := 2*P.card+1
    let s := (P.filter fun p => p≤L).card
    n < 125*((4*s+2*L+1)*primorial (2*s+1))^2 := by
  classical
  dsimp only
  let L := 2*P.card+1
  let small := P.filter fun p => p≤L
  let s := small.card
  let M := min L (2*s+1)
  let Q := P.filter fun p => p≤M
  have sm : Q.card ≤ s := Finset.card_le_card (fun p hp =>
    mem_filter.mpr ⟨(mem_filter.mp hp).1,((mem_filter.mp hp).2).trans (min_le_left ..)⟩)
  by_contra! huge
  have upper := primorial_mono (show 2*Q.card+1≤2*s+1 by omega)
  have left : radius Q.card≤(4*s+1)*primorial (2*s+1) := Nat.mul_le_mul (by omega) upper
  have right : 2*primorial M*L≤2*primorial (2*s+1)*L :=
    Nat.mul_le_mul_right L (Nat.mul_le_mul_left 2 (primorial_mono (min_le_right ..)))
  have bound := interval_incidence h M L ((Nat.mul_le_mul_left 125 (Nat.pow_le_pow_left
    (show radius Q.card+2*primorial M*L ≤ (4*s+2*L+1)*primorial (2*s+1) by
      convert Nat.add_le_add left right using 1; ring) 2)).trans huge)
  let W := P.filter fun p => M<p ∧ p≤L
  have ws : W ⊆ small := fun p hp => mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.2⟩
  have total : (∑ p∈W,L/p) ≤ s*(L/(2*s+1)) := calc
    _ ≤ ∑ _p∈W,L/(2*s+1) := by
      apply sum_le_sum
      intro p hp
      have cond := (mem_filter.mp hp).2
      have le : 2*s+1≤p := by dsimp [M] at cond;omega
      exact Nat.div_le_div_left le (by omega)
    _ ≤ _ := by simpa [nsmul_eq_mul] using Nat.mul_le_mul_right (L/(2*s+1)) (card_le_card ws)
  have tight := div_cap L s
  change 2*L ≤ 2*P.card+2*(∑ p∈W,L/p) at bound
  rw [Nat.mul_assoc] at tight
  dsimp only [L] at bound tight total
  omega

/-- An explicit inverse bound using only the ordinary prime-counting function. -/
theorem compressed_size {n : ℕ} {P : Finset ℕ} (h : DoublyObstructs n P) :
    let L := 2*P.card+1
    let q := Nat.primeCounting L
    n < 125*((4*q+2*L+1)*primorial (2*q+1))^2 := by
  have e := adaptive_size h
  dsimp only at *
  let L := 2*P.card+1
  have sub : P.filter (fun p => p≤L) ⊆ Nat.primesLE L := by
    intro p hp
    exact Nat.mem_primesLE.mpr ⟨(mem_filter.mp hp).2,(h.1 p (mem_filter.mp hp).1).1⟩
  have c := Finset.card_le_card sub
  rw [Nat.primesLE_card_eq_primeCounting] at c
  dsimp only [L] at c
  apply e.trans_le
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  exact Nat.mul_le_mul (by omega) (primorial_mono (by omega))

end TernaryObstructions
