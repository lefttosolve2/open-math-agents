import OMAStatements.S_oeis_a386316
import Mathlib

namespace OMA.ProofA386316

open OMA.S_oeis_a386316

lemma attains (n : ℕ) : ∃ x y : ℕ, n ≤ x*y ∧ a n = (x+2)*(y+2) ∧ x ≤ y := by
  have hnonempty : {v : ℕ | ∃ x y : ℕ, n ≤ x*y ∧ v = (x+2)*(y+2)}.Nonempty :=
    ⟨(n+2)*(1+2), n, 1, by simp, rfl⟩
  have hw : ∃ x y : ℕ, n ≤ x*y ∧ a n = (x+2)*(y+2) := Nat.sInf_mem hnonempty
  obtain ⟨x,y,hxy,ha⟩ := hw
  rcases le_total x y with hab | hba
  · exact ⟨x,y,hxy,ha,hab⟩
  · exact ⟨y,x,by simpa only [mul_comm] using hxy, by simpa only [mul_comm] using ha,hba⟩

lemma upper (n x y : ℕ) (h : n ≤ x*y) : a n ≤ (x+2)*(y+2) :=
  Nat.sInf_le (show (x+2)*(y+2) ∈ {v : ℕ | ∃ x y : ℕ, n ≤ x*y ∧ v = (x+2)*(y+2)} from
    ⟨x,y,h,rfl⟩)

lemma monotone_a : Monotone a := by
  intro m n h
  obtain ⟨x,y,hxy,ha,_⟩ := attains n
  rw [ha]
  exact upper m x y (h.trans hxy)

lemma pow_order (s i j : ℕ) (hs : 0 < s) (hij : i ≤ j) : s^i ≤ s^j := by
  have hp : 1 ≤ s^(j-i) := pow_pos hs _
  calc
    s^i = s^i * 1 := by simp
    _ ≤ s^i * s^(j-i) := Nat.mul_le_mul_left _ hp
    _ = s^j := by rw [← pow_add, Nat.add_sub_of_le hij]

lemma area_limit (s n : ℕ) (hs : 0 < s) (hn : n ≤ (2*s^4)^2) :
    a n ≤ n + 8*s^2 + 4*(n.sqrt + 1) + 4 := by
  let t := n.sqrt
  let d := ((t+1)^2 - n).sqrt
  let x := t+1-d
  let y := t+1+d
  have ht1 : t^2 ≤ n := Nat.sqrt_le' n
  have ht2 : n < (t+1)^2 := Nat.lt_succ_sqrt' n
  have ht : t ≤ 2*s^4 := by
    simpa only [t, Nat.sqrt_eq'] using Nat.sqrt_le_sqrt hn
  have hd1 : d^2 ≤ (t+1)^2 - n := Nat.sqrt_le' _
  have hd2 : (t+1)^2 - n < (d+1)^2 := Nat.lt_succ_sqrt' _
  have hd3 : d ≤ t+1 := by
    by_contra! h
    have he : (t+1)^2 < d^2 := by gcongr
    omega
  have hd4 : d ≤ 3*s^2 := by
    by_contra! h
    have hgap : (t+1)^2 = t^2 + 2*t + 1 := by ring
    have hbase : 1 ≤ s^4 := pow_pos hs _
    have hsquare : (3*s^2)^2 ≤ d^2 := by gcongr
    have hsmall : d^2 ≤ 5*s^4 := by omega
    nlinarith only [hbase, hsquare, hsmall]
  have hsum : x+d = t+1 := Nat.sub_add_cancel hd3
  have hproduct : x*y + d^2 = (t+1)^2 := by
    have he := congrArg (fun z : ℕ => z*(t+1+d)) hsum
    change (x+d)*(t+1+d) = (t+1)*(t+1+d) at he
    dsimp only [y]
    nlinarith only [he]
  have hxy : n ≤ x*y := by omega
  have hp : x*y ≤ n + 8*s^2 := by
    have hgap : (d+1)^2 = d^2 + 2*d+1 := by ring
    have hbase : 1 ≤ s^2 := pow_pos hs _
    omega
  have hsum' : x+y = 2*(t+1) := by dsimp only [y]; omega
  have houter : (x+2)*(y+2) = x*y + 4*(t+1)+4 := by nlinarith only [hsum']
  exact (upper n x y hxy).trans (by rw [houter]; omega)

lemma bounded_attains (s n : ℕ) (hs : 0 < s) (hn : n ≤ (2*s^4)^2) :
    ∃ x y : ℕ, x ≤ 10*s^4 ∧ y-x ≤ 10*s^3 ∧ x ≤ y ∧ a n = (x+2)*(y+2) := by
  obtain ⟨x,y,hxy,ha,horder⟩ := attains n
  let t := n.sqrt
  let z := y-x
  have ht : t ≤ 2*s^4 := by simpa only [t, Nat.sqrt_eq'] using Nat.sqrt_le_sqrt hn
  have ht0 : t^2 ≤ n := Nat.sqrt_le' n
  have harea := area_limit s n hs hn
  rw [ha] at harea
  change (x+2)*(y+2) ≤ n+8*s^2+4*(t+1)+4 at harea
  have hsum : x+y ≤ 2*(t+1)+4*s^2 := by nlinarith only [harea, hxy]
  have hbase : 1 ≤ s^4 := pow_pos hs _
  have hp24 : s^2 ≤ s^4 := pow_order s 2 4 hs (by omega)
  have hbound : x ≤ 10*s^4 := by omega
  have hz : x+z = y := by dsimp only [z]; omega
  have hproduct : (x+y)^2 = z^2+4*(x*y) := by rw [← hz]; ring
  have hsum2 : (x+y)^2 ≤ (2*(t+1)+4*s^2)^2 := by gcongr
  have hmul : t*s^2 ≤ 2*s^4*s^2 := Nat.mul_le_mul_right _ ht
  have hpow26 : s^2 ≤ s^6 := pow_order s 2 6 hs (by omega)
  have hpow46 : s^4 ≤ s^6 := pow_order s 4 6 hs (by omega)
  have hbase6 : 1 ≤ s^6 := pow_pos hs _
  have hsmall : z^2 ≤ 100*s^6 := by
    nlinarith only [hproduct, hsum2, hxy, ht0, hmul, ht, hpow26, hpow46, hbase6]
  have hdiff : z ≤ 10*s^3 := by
    by_contra! h
    have he : (10*s^3)^2 < z^2 := by gcongr
    nlinarith only [he,hsmall]
  exact ⟨x,y,hbound,hdiff,horder,ha⟩

lemma runs (L : ℕ) : ∃ n : ℕ, ∀ i : ℕ, i < L → a (n+i) = a n := by
  by_contra hno
  have hstrict (n : ℕ) : a n < a (n+L) := by
    apply lt_of_le_of_ne (monotone_a (by omega))
    intro he
    apply hno
    refine ⟨n, ?_⟩
    intro i hi
    apply le_antisymm
    · have h := monotone_a (show n+i ≤ n+L by omega)
      rwa [← he] at h
    · exact monotone_a (by omega)
  let s := 122*(L+1)
  let J := 122*s^7
  have hs : 0 < s := by dsimp [s]; omega
  let ix (i : Fin (J+1)) := (s^4)^2+i.val*L
  have hbudget : J*L ≤ (s^4)^2 := by
    calc
      J*L = s^7*(122*L) := by dsimp [J]; ring
      _ ≤ s^7*s := Nat.mul_le_mul_left _ (by dsimp [s]; omega)
      _ = (s^4)^2 := by ring
  have hb (i : Fin (J+1)) : ix i ≤ (2*s^4)^2 := by
    have ht := Nat.mul_le_mul_right L (Nat.le_of_lt_succ i.isLt)
    dsimp only [ix]
    rw [show (2*s^4)^2 = 4*(s^4)^2 by ring]
    omega
  have hchoices (i : Fin (J+1)) := bounded_attains s (ix i) hs (hb i)
  choose x y hx hy horder ha using hchoices
  have hbase4 : 0 < s^4 := pow_pos hs _
  have hbase3 : 0 < s^3 := pow_pos hs _
  let f (i : Fin (J+1)) : Fin (11*s^4) × Fin (11*s^3) :=
    ⟨⟨x i, by have := hx i; omega⟩, ⟨y i - x i, by have := hy i; omega⟩⟩
  have hsamples {i j : Fin (J+1)} (hij : i.val < j.val) : a (ix i) < a (ix j) := by
    have ht := Nat.mul_le_mul_right L (Nat.succ_le_of_lt hij)
    rw [Nat.succ_mul] at ht
    exact (hstrict (ix i)).trans_le (monotone_a (by dsimp only [ix]; omega))
  have hinj : Function.Injective f := by
    intro i j h
    have hxeq : x i = x j := congrArg (fun p : Fin (11*s^4) × Fin (11*s^3) => p.1.val) h
    have hdeq : y i-x i = y j-x j := congrArg (fun p : Fin (11*s^4) × Fin (11*s^3) => p.2.val) h
    have hyeq : y i = y j := by have := horder i; have := horder j; omega
    have hv : a (ix i) = a (ix j) := by rw [ha i,ha j,hxeq,hyeq]
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact ((ne_of_lt (hsamples hij)) hv).elim
    · exact hij
    · exact ((ne_of_lt (hsamples hij)) hv.symm).elim
  have hcard := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin, Fintype.card_prod] at hcard
  dsimp only [J] at hcard
  have hbase7 : 0 < s^7 := pow_pos hs _
  nlinarith only [hcard,hbase7]

end OMA.ProofA386316

open OMA.ProofA386316 in
set_option maxHeartbeats 1200000 in
theorem OMA.solution : type_of% @OMA.S_oeis_a386316.main := runs
