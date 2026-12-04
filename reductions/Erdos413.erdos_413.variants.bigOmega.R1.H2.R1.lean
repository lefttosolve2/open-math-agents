import OMAReductions.R_Erdos413_erdos_413_variants_bigOmega_R1
/-! The first two lags force a Sophie Germain pair. Separate the two possible
residue classes modulo 24. The parent's second moment removes all lags beyond
4t²+4t, at a cost of at most the candidate threshold divided by 2^(t+1). -/
-- Credit: @ordinarybob
namespace OMA.R_Erdos413_erdos_413_variants_bigOmega_R1_H2_R1
open Finset ArithmeticFunction
open scoped Omega
private def C (t J : ℕ) := (Icc (2^(2^t)) (2*2^(2^t))).filter fun n =>
  ∀ m ∈ range n,n-m ≤ J → m+Ω m ≤ n
private def K (t : ℕ) := 4*t^2+4*t
private def threshold (t : ℕ) := 2^(2^t-4*t^2)
private def P (t r : ℕ) := (C t (4*t)).filter fun n => n%24=r ∧ (n-1).Prime ∧ ((n-2)/2).Prime

private lemma prime_small_omega {n : ℕ} (hn : 1<n) (ho : Ω n ≤ 1) : n.Prime := by
  apply cardFactors_eq_one_iff_prime.mp
  have z : Ω n ≠ 0 := by intro hz; rcases cardFactors_eq_zero_iff_eq_zero_or_one.mp hz with h|h <;> omega
  omega

lemma prime_gate {n J : ℕ} (hn : 12 ≤ n) (hj : 2 ≤ J)
    (pass : ∀ m ∈ range n,n-m ≤ J → m+Ω m ≤ n) :
    n%12=0 ∧ (n-1).Prime ∧ ((n-2)/2).Prime := by
  have l1:=pass (n-1) (mem_range.mpr (by omega)) (by omega)
  have pa : (n-1).Prime:=prime_small_omega (by omega) (by omega)
  obtain ⟨a,ha⟩:=pa.odd_of_ne_two (by omega)
  have eq : n-2=2*((n-2)/2) := by omega
  have l2:=pass (n-2) (mem_range.mpr (by omega)) (by omega)
  have add : Ω (n-2)=1+Ω ((n-2)/2) := by
    conv_lhs => rw [eq,cardFactors_mul (by decide) (by omega)]
    rw [cardFactors_apply_prime Nat.prime_two]
  have pb : ((n-2)/2).Prime:=prime_small_omega (by omega) (by omega)
  obtain ⟨b,hb⟩:=pb.odd_of_ne_two (by omega)
  have m3 {p : ℕ} (hp : p.Prime) (pg : 3<p) : p%3≠0 := by
    intro hz
    have hh:=(Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hz)
    omega
  let u:=(n-2)/2
  have hp3:=m3 pa (by omega)
  have hu3 : u%3≠0 :=m3 pb (by omega)
  have e1 : n-1=2*u+1 := by dsimp [u];omega
  have e2 : n=2*u+2 := by dsimp [u];omega
  have hrem : u%3=2 := by
    by_contra no
    have rem : u%3=1 := by omega
    apply hp3;rw [e1,Nat.add_mod,Nat.mul_mod,rem]
  have d3 : 3 ∣ n := Nat.dvd_of_mod_eq_zero (by rw [e2,Nat.add_mod,Nat.mul_mod,hrem])
  have d4 : 4 ∣ n := ⟨b+1,by omega⟩
  have dd : 12 ∣ n := Nat.lcm_dvd d3 d4
  exact ⟨Nat.mod_eq_zero_of_dvd dd,pa,pb⟩

private lemma parts (t : ℕ) (ht : 3 ≤ t) :
    C t (4*t)=P t 0 ∪ P t 12 ∧ Disjoint (P t 0) (P t 12) := by
  have large : 12 ≤ 2^(2^t) := by
    have tt : 2^3 ≤ 2^t := Nat.pow_le_pow_right (by decide) ht
    have :=Nat.pow_le_pow_right (n:=2) (by decide) tt
    norm_num at this;omega
  constructor
  · ext n
    simp only [P,mem_union,mem_filter]
    constructor
    · intro hh
      have hg:=prime_gate ((large.trans (mem_Icc.mp (mem_filter.mp hh).1).1)) (by omega : 2≤4*t) (mem_filter.mp hh).2
      rcases (show n%24=0 ∨ n%24=12 by omega) with ha|ha
      · exact Or.inl ⟨hh,ha,hg.2⟩
      · exact Or.inr ⟨hh,ha,hg.2⟩
    · rintro (⟨h,_⟩|⟨h,_⟩) <;> exact h
  · apply disjoint_left.mpr
    intro n ha hb
    have := (mem_filter.mp ha).2.1;have :=(mem_filter.mp hb).2.1;omega

lemma long_tail (t B : ℕ)
    (hm : (∑ m ∈ range (2*2^(2^t)+1),2^Ω m) ≤ 2^(2^t+3*t))
    (weight : ∀ J, 2^J*((range (2*2^(2^t)+1)).biUnion fun m => Ico (m+J) (m+Ω m)).card ≤
      ∑ m ∈ range (2*2^(2^t)+1),2^Ω m) :
    2^(t+1)*(C t (K t) \ C t B).card ≤ threshold t := by
  let J:=K t+1
  let D:=(range (2*2^(2^t)+1)).biUnion fun m => Ico (m+J) (m+Ω m)
  have sub : C t (K t) \ C t B ⊆ D := by
    intro n hn
    obtain ⟨good,bad⟩:=mem_sdiff.mp hn
    obtain ⟨band,ok⟩:=mem_filter.mp good
    have fail : ¬∀ m ∈ range n,n-m≤B → m+Ω m ≤ n := fun h => bad (mem_filter.mpr ⟨band,h⟩)
    push Not at fail
    obtain ⟨m,ml,_,viol⟩:=fail
    have far : K t<n-m := by by_contra! near;exact (not_lt_of_ge (ok m ml near)) viol
    apply mem_biUnion.mpr
    refine ⟨m,mem_range.mpr ?_,mem_Ico.mpr ⟨?_,viol⟩⟩
    · have :=mem_range.mp ml;have :=(mem_Icc.mp band).2;omega
    · dsimp [J];omega
  have bound : 2^J*(C t (K t) \ C t B).card ≤ 2^(2^t+3*t) :=
    (Nat.mul_le_mul_left _ (card_le_card sub)).trans ((weight J).trans hm)
  let e:=4*t^2+3*t
  have je : J=e+(t+1) := by dsimp [J,e,K];omega
  have upper : 2^(2^t+3*t) ≤ 2^e*threshold t := by
    unfold threshold
    rw [←pow_add]
    apply Nat.pow_le_pow_right (by decide)
    dsimp [e];omega
  have res:=bound.trans upper
  rw [je,pow_add,Nat.mul_assoc] at res
  exact Nat.le_of_mul_le_mul_left res (by positivity)


/-- Candidate losses in the class 0 modulo 24, tested only through lag 4t²+4t. -/
def H1 : Prop := ∃ T : ℕ, ∀ t ≥ T,
  2*threshold t < (C t (4*t)).card →
  2*2^t*(P t 0 \ C t (K t)).card ≤ (2^t-1)*(P t 0).card

/-- The other possible class of Sophie Germain candidates, 12 modulo 24. -/
def H2 : Prop := ∃ T : ℕ, ∀ t ≥ T,
  2*threshold t < (C t (4*t)).card →
  2*2^t*(P t 12 \ C t (K t)).card ≤ (2^t-1)*(P t 12).card

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_variants_bigOmega_R1.H2 := by
  intro h1 h2
  obtain ⟨T0,h0⟩:=h1
  obtain ⟨T12,h12⟩:=h2
  obtain ⟨TM,hM⟩:=(show ∃ T : ℕ, ∀ t ≥ T,
    (∑ m ∈ range (2*2^(2^t)+1),2^Ω m) ≤ 2^(2^t+3*t) from OMA.R_Erdos413_erdos_413_variants_bigOmega_R1.elementary_exact_moment)
  refine ⟨max 3 (max T0 (max T12 TM)),?_⟩
  intro t ht
  change 2*threshold t < (C t (4*t)).card → 2*(C t (4*t) \ C t (8*t^2)).card ≤ (C t (4*t)).card
  intro plenty
  have ht3 : 3≤t := by omega
  have a:=h0 t (by omega) plenty
  have b:=h12 t (by omega) plenty
  have tail:=long_tail t (8*t^2) (hM t (by omega))
    (fun J => OMA.R_Erdos413_erdos_413_variants_bigOmega_R1.weighted_interval_union (fun m => Ω m) _ J)
  set A:=C t (4*t) with eqA
  let z:=2^t
  let X:=P t 0 \ C t (K t)
  let Y:=P t 12 \ C t (K t)
  let Z:=C t (K t) \ C t (8*t^2)
  change 2*z*X.card ≤ (z-1)*(P t 0).card at a
  change 2*z*Y.card ≤ (z-1)*(P t 12).card at b
  have cover : A \ C t (8*t^2) ⊆ (X ∪ Y) ∪ Z := by
    intro n nh
    obtain ⟨inA,out⟩:=mem_sdiff.mp nh
    by_cases mid : n ∈ C t (K t)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨mid,out⟩)
    · have hh : n ∈ P t 0 ∪ P t 12 := by rwa [←(parts t ht3).1,←eqA]
      rcases mem_union.mp hh with h|h
      · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨h,mid⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨h,mid⟩))
  have total : (A \ C t (8*t^2)).card ≤ X.card+Y.card+Z.card :=
    (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  have ps : A.card=(P t 0).card+(P t 12).card := by rw [eqA,(parts t ht3).1,card_union_of_disjoint (parts t ht3).2]
  have head : 2*z*(X.card+Y.card) ≤ (z-1)*A.card := by
    rw [ps,Nat.mul_add,Nat.mul_add];exact Nat.add_le_add a b
  have rest : 2*z*Z.card ≤ A.card := by
    have h : 2*z*Z.card ≤ threshold t := by simpa only [z,Z,pow_succ,Nat.mul_comm (2^t) 2] using tail
    exact h.trans (by omega)
  have zp : 0 < z := by dsimp [z];positivity
  have budget : (z-1)*A.card+A.card=z*A.card := by
    rw [←Nat.succ_mul,show (z-1).succ=z by omega]
  have bound : 2*z*(A \ C t (8*t^2)).card ≤ z*A.card := by
    calc _ ≤ 2*z*(X.card+Y.card+Z.card) := Nat.mul_le_mul_left _ total
         _ = 2*z*(X.card+Y.card)+2*z*Z.card := Nat.mul_add _ _ _
         _ ≤ (z-1)*A.card+A.card := Nat.add_le_add head rest
         _ = _ := budget
  rw [Nat.mul_comm 2 z,Nat.mul_assoc] at bound
  exact Nat.le_of_mul_le_mul_left bound zp

end OMA.R_Erdos413_erdos_413_variants_bigOmega_R1_H2_R1

