import OMAReductions.R_Erdos1003_erdos_1003_R1

-- Reduction Erdos1003.erdos_1003.R1.H2.R3 of step Erdos1003.erdos_1003.R1.H2
-- Credit: @vovakirdan

/-!
# Adjacent equal totients with bounded prime support

For every K only finitely many solutions have at most K distinct
prime factors between the two neighbours. Indeed, include 2 and
reveal the small prime factors on each side. The two truncated Euler
products cannot be equal: the largest prime occurs on exactly one
side after clearing denominators. Their nonzero gap cannot be
compensated by just K sufficiently large new prime factors.

Iterate this observation with a growing cutoff. It gives necessity
as well as sufficiency of the support-growth criterion below.
-/

namespace OMA.R_Erdos1003_erdos_1003_R1_H2_R3
open Finset
open scoped Nat

lemma tail_cost (L : ℕ) (S : Finset ℕ) (h : ∀ p ∈ S, L < p) :
    L*(∏ p ∈ S, p) ≤ L*(∏ p ∈ S, (p-1)) + S.card*(∏ p ∈ S, p) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hL := h p (mem_insert_self _ _)
    have hle : (∏ q ∈ S, (q-1)) ≤ ∏ q ∈ S, q :=
      Finset.prod_le_prod' (fun q _ => Nat.sub_le q 1)
    have hcost := Nat.mul_le_mul_left p (ih (fun q hq => h q (mem_insert_of_mem hq)))
    rw [prod_insert hp,prod_insert hp,card_insert_of_notMem hp]
    have hstep := Nat.mul_le_mul hL.le hle
    have hh : p-1+1=p := by omega
    nlinarith only [hcost,hstep,congrArg (fun z => L*z*(∏ q ∈ S, (q-1))) hh]

lemma gap_left (R S : Finset ℕ) (hr : ∀ p ∈ R, p.Prime) (hs : ∀ p ∈ S, p.Prime)
    (hd : Disjoint R S) (p : ℕ) (hp : p ∈ R) (hm : ∀ q ∈ R, q ≤ p) :
    (∏ q ∈ R, (q-1))*(∏ q ∈ S, q) ≠ (∏ q ∈ S, (q-1))*(∏ q ∈ R, q) := by
  intro he
  have pp := hr p hp
  have hdiv : p ∣ (∏ q ∈ R, (q-1))*(∏ q ∈ S, q) := by
    rw [he]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q => q) hp) _
  rcases pp.dvd_mul.mp hdiv with h|h
  · obtain ⟨q,hq,hpq⟩ := (pp.prime.dvd_finsetProd_iff _).mp h
    have := (hr q hq).two_le
    have := Nat.le_of_dvd (show 0 < q-1 by omega) hpq
    have := hm q hq
    omega
  · obtain ⟨q,hq,hpq⟩ := (pp.prime.dvd_finsetProd_iff _).mp h
    have heq := (Nat.prime_dvd_prime_iff_eq pp (hs q hq)).mp hpq
    exact Finset.disjoint_left.mp hd hp (heq.symm ▸ hq)

lemma gap (R S : Finset ℕ) (hr : ∀ p ∈ R, p.Prime) (hs : ∀ p ∈ S, p.Prime)
    (hd : Disjoint R S) (hne : (R ∪ S).Nonempty) :
    (∏ q ∈ R, (q-1))*(∏ q ∈ S, q) ≠ (∏ q ∈ S, (q-1))*(∏ q ∈ R, q) := by
  rcases Finset.mem_union.mp (Finset.max'_mem _ hne) with hp|hp
  · exact gap_left R S hr hs hd _ hp (fun q hq => Finset.le_max' _ q (mem_union_left _ hq))
  · exact (gap_left S R hs hr hd.symm _ hp
      (fun q hq => Finset.le_max' _ q (mem_union_right _ hq))).symm

lemma separation {a b D K L n U V X : ℕ}
    (hab : a < b) (hb : b ≤ D) (hl : (K+1)*D < L) (hn : L < n)
    (hx : 0 < X) (hu : U ≤ X) (hv : L*X ≤ L*V+K*X) :
    (n+1)*a*U < n*b*V := by
  have hgap : K*b+a < L := by
    nlinarith only [Nat.mul_le_mul_left K hb,hb,hab,hl]
  have hmain : L*(a*X)+a*X < L*(b*V) := by
    have hh := Nat.mul_lt_mul_of_pos_right hgap hx
    have ht := Nat.mul_le_mul_left (L*X) (show a+1 ≤ b by omega)
    nlinarith only [hh,ht,Nat.mul_le_mul_left b hv]
  have hl0 : 0 < L := by omega
  apply Nat.lt_of_mul_lt_mul_left (a := L)
  have he := Nat.mul_le_mul_right (a*X) hn.le
  have hs := Nat.mul_le_mul_left (L*(n+1)*a) hu
  nlinarith only [he,hs,Nat.mul_lt_mul_of_pos_left hmain (show 0 < n by omega)]

lemma tail_pair {K L : ℕ} (R S : Finset ℕ)
    (hc : R.card ≤ K) (hr : ∀ p ∈ R, L < p) :
    (∏ p ∈ R, (p-1))*(∏ q ∈ S, q) ≤ (∏ p ∈ R, p)*(∏ q ∈ S, q) ∧
    L*((∏ p ∈ R, p)*(∏ q ∈ S, q)) ≤
      L*((∏ p ∈ R, (p-1))*(∏ q ∈ S, q)) + K*((∏ p ∈ R, p)*(∏ q ∈ S, q)) := by
  refine ⟨Nat.mul_le_mul_right _ (prod_le_prod' (fun p _ => Nat.sub_le p 1)),?_⟩
  have hh := (tail_cost L R hr).trans
    (Nat.add_le_add_left (Nat.mul_le_mul_right _ hc) _)
  simpa only [add_mul,mul_assoc] using Nat.mul_le_mul_right (∏ q ∈ S,q) hh

lemma small_bound (S : Finset ℕ) {c K : ℕ} (hc : 2 ≤ c) (hk : S.card ≤ K) :
    (∏ p ∈ S.filter (· ≤ c), p) ≤ c^K := by
  calc
    _ ≤ ∏ _p ∈ S.filter (· ≤ c), c := prod_le_prod' (fun p hp => (mem_filter.mp hp).2)
    _ ≤ c^K := by
      rw [prod_const]
      exact Nat.pow_le_pow_right (by omega) ((card_filter_le _ _).trans hk)

lemma reveal {K c L n : ℕ} (hc : 2 ≤ c) (hl : (K+1)*(c^K*c^K) < L)
    (hn : L < n) (hφ : n.totient = (n+1).totient)
    (hk : (n.primeFactors ∪ (n+1).primeFactors).card ≤ K) :
    ∃ p ∈ n.primeFactors ∪ (n+1).primeFactors, c < p ∧ p ≤ L := by
  let R := n.primeFactors
  let S := (n+1).primeFactors
  let A := R.filter (· ≤ c)
  let B := S.filter (· ≤ c)
  let U := R.filter (fun p => ¬ p ≤ c)
  let V := S.filter (fun p => ¬ p ≤ c)
  have hr : R.card ≤ K := (card_le_card (subset_union_left (s₁:=R) (s₂:=S))).trans hk
  have hs : S.card ≤ K := (card_le_card (subset_union_right (s₁:=R) (s₂:=S))).trans hk
  have hrp : ∀ p ∈ R, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors h
  have hsp : ∀ p ∈ S, p.Prime := fun _ h => Nat.prime_of_mem_primeFactors h
  have hdis : Disjoint R S := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp hq
    have hh := Nat.dvd_of_mem_primeFactors hp
    have hi := Nat.dvd_of_mem_primeFactors hq
    have h1 := Nat.dvd_sub hi hh
    exact (hrp p hp).not_dvd_one (by simpa using h1)
  have hne : (A ∪ B).Nonempty := by
    refine ⟨2,?_⟩
    rw [mem_union]
    by_cases h : 2 ∣ n
    · exact Or.inl (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,h,by omega⟩,hc⟩)
    · exact Or.inr (mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨Nat.prime_two,by omega,by omega⟩,hc⟩)
  let a := (∏ p ∈ A, (p-1))*(∏ q ∈ B, q)
  let b := (∏ q ∈ B, (q-1))*(∏ p ∈ A, p)
  have hgap : a ≠ b :=
    gap A B (fun p hp => hrp p (mem_filter.mp hp).1) (fun p hp => hsp p (mem_filter.mp hp).1)
      (hdis.mono (filter_subset _ _) (filter_subset _ _)) hne
  have ha : a ≤ c^K*c^K := Nat.mul_le_mul
    ((prod_le_prod' (fun p (_ : p ∈ A) => Nat.sub_le p 1)).trans (small_bound R hc hr))
    (small_bound S hc hs)
  have hb : b ≤ c^K*c^K := Nat.mul_le_mul
    ((prod_le_prod' (fun p (_ : p ∈ B) => Nat.sub_le p 1)).trans (small_bound S hc hs))
    (small_bound R hc hr)
  by_contra hnone
  have hu : ∀ p ∈ U, L < p := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    exact lt_of_not_ge (fun h => hnone ⟨p,mem_union_left S h₁,by omega,h⟩)
  have hv : ∀ p ∈ V, L < p := by
    intro p hp
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hp
    exact lt_of_not_ge (fun h => hnone ⟨p,mem_union_right R h₁,by omega,h⟩)
  let X := (∏ p ∈ U, p)*(∏ q ∈ V, q)
  let x := (∏ p ∈ U, (p-1))*(∏ q ∈ V, q)
  let y := (∏ q ∈ V, (q-1))*(∏ p ∈ U, p)
  have hX : 0 < X := Nat.mul_pos
    (Finset.prod_pos (fun p hp => lt_of_le_of_lt (Nat.zero_le L) (hu p hp)))
    (Finset.prod_pos (fun p hp => lt_of_le_of_lt (Nat.zero_le L) (hv p hp)))
  have hx : x ≤ X ∧ L*X ≤ L*x+K*X :=
    tail_pair U V ((card_filter_le _ _).trans hr) hu
  have hy : y ≤ X ∧ L*X ≤ L*y+K*X := by
    unfold X
    rw [mul_comm (∏ p ∈ U,p) (∏ q ∈ V,q)]
    exact tail_pair V U ((card_filter_le _ _).trans hs) hv
  have hid : n*a*x=(n+1)*b*y := by
    have he : n*(∏ p ∈ R, (p-1))*(∏ q ∈ S, q) =
        (n+1)*(∏ q ∈ S, (q-1))*(∏ p ∈ R, p) := by
      unfold R S
      rw [← Nat.totient_mul_prod_primeFactors,← Nat.totient_mul_prod_primeFactors,hφ]
      ac_rfl
    rw [← prod_filter_mul_prod_filter_not R (· ≤ c) (fun p => p-1),
        ← prod_filter_mul_prod_filter_not S (· ≤ c) (fun p => p-1),
        ← prod_filter_mul_prod_filter_not R (· ≤ c) (fun p => p),
        ← prod_filter_mul_prod_filter_not S (· ≤ c) (fun p => p)] at he
    unfold a b x y A B U V
    convert he using 1 <;> ac_rfl
  rcases lt_or_gt_of_ne hgap with hab|hba
  · have hh := separation hab hb hl hn hX hx.1 hy.2
    have hh₁ := Nat.mul_le_mul_right x (Nat.mul_le_mul_right a (Nat.le_succ n))
    have hh₂ := Nat.mul_le_mul_right y (Nat.mul_le_mul_right b (Nat.le_succ n))
    exact (not_le_of_gt hh) (hh₂.trans (hid.symm.le.trans hh₁))
  · exact (ne_of_lt (separation hba ha hl hn hX hy.1 hx.2)) hid.symm

lemma many_small (K i : ℕ) :
    ∃ c : ℕ, 2 ≤ c ∧ ∀ n : ℕ, c < n → n.totient = (n+1).totient →
      (n.primeFactors ∪ (n+1).primeFactors).card ≤ K →
      i ≤ ((n.primeFactors ∪ (n+1).primeFactors).filter (· ≤ c)).card := by
  induction i with
  | zero => exact ⟨2, le_rfl,fun _ _ _ _ => Nat.zero_le _⟩
  | succ i ih =>
    obtain ⟨c,hc,h⟩ := ih
    let L := (K+1)*(c^K*c^K)+c+1
    have hl : (K+1)*(c^K*c^K) < L := by unfold L; omega
    have hcl : c ≤ L := by unfold L; omega
    refine ⟨L,hc.trans hcl,?_⟩
    intro n hn he hk
    obtain ⟨p,hp,hpc,hpl⟩ := reveal hc hl hn he hk
    let S := n.primeFactors ∪ (n+1).primeFactors
    have sub : S.filter (· ≤ c) ⊆ S.filter (· ≤ L) := by
      intro q hq
      obtain ⟨hq,hb⟩ := mem_filter.mp hq
      exact mem_filter.mpr ⟨hq,hb.trans hcl⟩
    have hlt : S.filter (· ≤ c) ⊂ S.filter (· ≤ L) := by
      apply (Finset.ssubset_iff_of_subset sub).mpr
      exact ⟨p,mem_filter.mpr ⟨hp,hpl⟩,fun hh => (not_le_of_gt hpc) (mem_filter.mp hh).2⟩
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (h n (hcl.trans_lt hn) he hk) (card_lt_card hlt))

/-- Uniform finiteness at every fixed total support bound. -/
theorem bounded_support (K : ℕ) : ∃ c : ℕ, ∀ n : ℕ, n.totient = (n+1).totient →
    (n.primeFactors ∪ (n+1).primeFactors).card ≤ K → n ≤ c := by
  obtain ⟨c,_,h⟩ := many_small K (K+1)
  refine ⟨c,fun n he hk => le_of_not_gt fun hn => ?_⟩
  exact Nat.not_succ_le_self K ((h n hn he hk).trans ((card_filter_le _ _).trans hk))

/-- Extension when the even member of the given pair is divisible by four. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n.totient = (n+1).totient → 4 ∣ n*(n+1) →
    ∃ m : ℕ, 1 ≤ m ∧ m.totient = (m+1).totient ∧
      (n.primeFactors ∪ (n+1).primeFactors).card < (m.primeFactors ∪ (m+1).primeFactors).card

/-- Extension when the even member of the given pair is twice an odd integer. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n.totient = (n+1).totient → ¬ 4 ∣ n*(n+1) →
    ∃ m : ℕ, 1 ≤ m ∧ m.totient = (m+1).totient ∧
      (n.primeFactors ∪ (n+1).primeFactors).card < (m.primeFactors ∪ (m+1).primeFactors).card

lemma product_iff (n : ℕ) :
    n * (∏ p ∈ n.primeFactors, (p - 1)) * (∏ q ∈ (n + 1).primeFactors, q) =
      (n + 1) * (∏ q ∈ (n + 1).primeFactors, (q - 1)) * (∏ p ∈ n.primeFactors, p) ↔
    n.totient = (n+1).totient := by
  have ha : 0 < ∏ p ∈ n.primeFactors, p := prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hb : 0 < ∏ p ∈ (n+1).primeFactors, p := prod_pos (fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  rw [← Nat.totient_mul_prod_primeFactors, ← Nat.totient_mul_prod_primeFactors,
    mul_assoc,mul_assoc,mul_comm (∏ p ∈ (n+1).primeFactors,p) (∏ p ∈ n.primeFactors,p)]
  exact mul_left_inj' (Nat.mul_pos ha hb).ne'

/-- The extension principles follow from the original question,
by the uniform bound. No prime-support growth has to be assumed
in a solution of the original problem. -/
theorem necessary (h : OMA.R_Erdos1003_erdos_1003_R1.H2) : H1 ∧ H2 := by
  have nextSupport (n : ℕ) : ∃ m : ℕ, 1 ≤ m ∧ m.totient = (m+1).totient ∧
      (n.primeFactors ∪ (n+1).primeFactors).card < (m.primeFactors ∪ (m+1).primeFactors).card := by
    obtain ⟨c,hc⟩ := bounded_support (n.primeFactors ∪ (n+1).primeFactors).card
    obtain ⟨m,hm,hpos,he⟩ := h (c+1)
    have hφ := (product_iff m).mp he
    exact ⟨m,hpos,hφ,lt_of_not_ge (fun hh => (not_le_of_gt hm) (hc m hφ hh))⟩
  exact ⟨fun n _ _ _ => nextSupport n,fun n _ _ _ => nextSupport n⟩

theorem main : H1 → H2 → OMA.R_Erdos1003_erdos_1003_R1.H2 := by
  intro h₁ h₂ N
  have grow (K : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ n.totient = (n+1).totient ∧
      K ≤ (n.primeFactors ∪ (n+1).primeFactors).card := by
    induction K with
    | zero => exact ⟨1,by decide,by decide,Nat.zero_le _⟩
    | succ K ih =>
      obtain ⟨n,hn,he,hk⟩ := ih
      obtain ⟨m,hm,hφ,hr⟩ := (em (4 ∣ n*(n+1))).elim (h₁ n hn he) (h₂ n hn he)
      exact ⟨m,hm,hφ,Nat.succ_le_of_lt (hk.trans_lt hr)⟩
  obtain ⟨n,hn,he,hk⟩ := grow (N+2)
  have sub : n.primeFactors ∪ (n+1).primeFactors ⊆ range (n+2) := by
    intro p hp
    rw [mem_range]
    rcases mem_union.mp hp with h|h
    · have := Nat.le_of_dvd hn (Nat.dvd_of_mem_primeFactors h)
      omega
    · have := Nat.le_of_dvd (Nat.succ_pos n) (Nat.dvd_of_mem_primeFactors h)
      omega
  have hb := hk.trans (card_le_card sub)
  rw [card_range] at hb
  exact ⟨n,by omega,hn,(product_iff n).mpr he⟩

end OMA.R_Erdos1003_erdos_1003_R1_H2_R3
