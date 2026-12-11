import OMAReductions.R_mo_388795_R3

/-!
For the polynomial indexed from zero, divisibility by 2, 3 and 5 repeats
after 60 offsets. The 60 finite checks bound the number of prime candidates
discarded on passing to a contained width-66 window. This removes widths
74 and 78 completely and restricts the independent width-89 case.
-/

namespace SolverB.Quad
open Finset
private def val (n : ℕ) := (n*n+n+4)/2
private def allow (n : ℕ) : Bool := val n % 2 != 0 && val n % 3 != 0 && val n % 5 != 0
private def mask (b w : ℕ) := (range w).filter fun i => allow (b+i)
private def outside (b w s t : ℕ) := (mask b w).filter fun i => i < s ∨ s+t ≤ i
private def actual (b w : ℕ) := (range w).filter fun i => (val (b+i)).Prime

lemma shift (n : ℕ) : val (n+60) = val n + 30*(2*n+61) := by
  unfold val
  rw [show (n+60)*(n+60)+(n+60)+4 = n*n+n+4+2*(30*(2*n+61)) by ring]
  omega

lemma period (n i : ℕ) : allow (n+i) = allow ((n%60)+i) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < 60
    · simp [Nat.mod_eq_of_lt small]
    · have eq : n+i = ((n-60)+i)+60 := by omega
      have red : n%60=(n-60)%60 := by omega
      rw [eq,red,←ih (n-60) (by omega)]
      unfold allow
      rw [shift]
      have h2 : (val (n-60+i)+30*(2*(n-60+i)+61))%2 = val (n-60+i)%2 := by omega
      have h3 : (val (n-60+i)+30*(2*(n-60+i)+61))%3 = val (n-60+i)%3 := by omega
      have h5 : (val (n-60+i)+30*(2*(n-60+i)+61))%5 = val (n-60+i)%5 := by omega
      rw [h2,h3,h5]

lemma prime_allows {n : ℕ} (hn : 50 ≤ n) (hp : (val n).Prime) : allow n := by
  have big : 5 < val n := by
    unfold val
    have h:=Nat.mul_le_mul hn hn
    omega
  have test (p : ℕ) (h1 : 1 < p) (h2 : p ≤ 5) : val n % p ≠ 0 := by
    intro eq
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero eq) with h | h <;> omega
  have odd : val n % 2 = 1 := by have := test 2 (by decide) (by decide);omega
  simp [allow,odd,test 3 (by decide) (by decide),test 5 (by decide) (by decide)]

lemma actual_sub {b w : ℕ} (hb : 50 ≤ b) : actual b w ⊆ mask (b%60) w := by
  intro i hi
  obtain ⟨ir,hp⟩:=mem_filter.mp hi
  exact mem_filter.mpr ⟨ir,(period b i) ▸ prime_allows (by omega) hp⟩

lemma transfer {b w s t : ℕ} (hb : 50 ≤ b) :
    (actual b w).card ≤ (actual (b+s) t).card + (outside (b%60) w s t).card := by
  let e : ℕ ↪ ℕ := ⟨fun j => s+j, fun a b h => Nat.add_left_cancel h⟩
  have h : actual b w ⊆ (actual (b+s) t).map e ∪ outside (b%60) w s t := by
    intro i hi
    by_cases left : s ≤ i
    · by_cases right : i < s+t
      · apply mem_union_left
        apply mem_map.mpr
        refine ⟨i-s,mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
        · have hp:=(mem_filter.mp hi).2
          simpa only [show (b+s)+(i-s)=b+i by omega] using hp
        · change s+(i-s)=i;omega
      · exact mem_union_right _ (mem_filter.mpr ⟨actual_sub hb hi,Or.inr (by omega)⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨actual_sub hb hi,Or.inl (by omega)⟩)
  simpa only [card_map] using (card_le_card h).trans (card_union_le ..)

private def r66 : List ℕ := [1,2,3,4,5,6,9,13,14,16,17,18,21,24,25,26,27,28,29,30,33,36,37,38,40,41,45,48,49,50,51,52,53]
private def r89 : List ℕ := [2,3,4,5,6,13,14,17,18,25,26,27,28,29]

private def test (r w k : ℕ) : Bool :=
  decide ((mask r w).card ≤ k) || (List.range (w-66+1)).any (fun s => decide ((outside r w s 66).card ≤ k-17))

theorem test_sound {b w k : ℕ} (hb : 50 ≤ b) (hk : 17 ≤ k)
    (h : test (b%60) w k) (h66 : ∀ s : ℕ, s ≤ w-66 → (actual (b+s) 66).card ≤ 17) :
    (actual b w).card ≤ k := by
  simp only [test,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true,List.mem_range] at h
  rcases h with hc | ⟨s,hs,hc⟩
  · exact (card_le_card (actual_sub hb)).trans hc
  · have := transfer (s:=s) (t:=66) (w:=w) hb
    have := h66 s (by omega)
    omega

end SolverB.Quad

namespace SolverB.Quad

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem check66 : ∀ r : Fin 60, r.val ∈ r66 ∨ (mask r 66).card ≤ 17 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem check74 : ∀ r : Fin 60, test r 74 19 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem check78 : ∀ r : Fin 60, test r 78 20 := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem check89 : ∀ r : Fin 60, r.val ∈ r89 ∨ test r 89 22 := by decide +kernel

theorem cover66 {b : ℕ} (hb : 50 ≤ b) (h : b%60 ∈ r66 → (actual b 66).card ≤ 17) :
    (actual b 66).card ≤ 17 := by
  rcases check66 ⟨b%60,Nat.mod_lt _ (by decide)⟩ with hr | hc
  · exact h hr
  · exact (Finset.card_le_card (actual_sub hb)).trans hc

theorem cover74 {b : ℕ} (hb : 50 ≤ b) (h66 : ∀ s : ℕ, s ≤ 8 → (actual (b+s) 66).card ≤ 17) :
    (actual b 74).card ≤ 19 :=
  test_sound hb (by decide) (check74 ⟨b%60,Nat.mod_lt _ (by decide)⟩) h66
theorem cover78 {b : ℕ} (hb : 50 ≤ b) (h66 : ∀ s : ℕ, s ≤ 12 → (actual (b+s) 66).card ≤ 17) :
    (actual b 78).card ≤ 20 :=
  test_sound hb (by decide) (check78 ⟨b%60,Nat.mod_lt _ (by decide)⟩) h66
theorem cover89 {b : ℕ} (hb : 50 ≤ b) (h : b%60 ∈ r89 → (actual b 89).card ≤ 22)
    (h66 : ∀ s : ℕ, s ≤ 23 → (actual (b+s) 66).card ≤ 17) :
    (actual b 89).card ≤ 22 := by
  rcases check89 ⟨b%60,Nat.mod_lt _ (by decide)⟩ with hr | hc
  · exact h hr
  · exact test_sound hb (by decide) hc h66
end SolverB.Quad

namespace SolverB.Quad
open Finset

theorem count_eq (b w : ℕ) : OMA.S_mo_388795.C (b+1) (b+w) = (actual b w).card := by
  let e : ℕ ↪ ℕ := ⟨fun i => b+i+1,fun x y h => by change b+x+1=b+y+1 at h;omega⟩
  have eq : (actual b w).map e =
      (Icc (b+1) (b+w)).filter fun n => ((n^2-n+4)/2).Prime := by
    ext n
    rw [mem_map,mem_filter,mem_Icc]
    constructor
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨hir,hp⟩:=mem_filter.mp hi
      have hil := mem_range.mp hir
      change (b+1 ≤ b+i+1 ∧ b+i+1 ≤ b+w) ∧ (((b+i+1)^2-(b+i+1)+4)/2).Prime
      refine ⟨⟨by omega,by omega⟩,?_⟩
      rw [show (b+i+1)^2=(b+i)*(b+i)+(b+i)+(b+i+1) by ring,Nat.add_sub_cancel]
      exact hp
    · rintro ⟨⟨hl,hh⟩,hp⟩
      refine ⟨n-(b+1),mem_filter.mpr ⟨mem_range.mpr (by omega),?_⟩,?_⟩
      · have eq : b+(n-(b+1))+1=n := by omega
        rw [←eq] at hp
        simpa only [val,show ∀ a : ℕ, (a+1)^2-(a+1)+4 = a*a+a+4 by
          intro a;rw [show (a+1)^2=a*a+a+(a+1) by ring,Nat.add_sub_cancel]] using hp
      · change b+(n-(b+1))+1=n;omega
  change ((Icc (b+1) (b+w)).filter _).card = (actual b w).card
  rw [←eq,card_map]

lemma actual_succ (n : ℕ) : (actual 0 (n+1)).card = (actual 0 n).card + (if (val n).Prime then 1 else 0) := by
  classical
  by_cases h : (val n).Prime <;> simp [actual,Finset.range_add_one,Finset.filter_insert,h,Finset.mem_filter]
private def isPrime (n : ℕ) : Bool := decide (2 ≤ n) &&
  (List.range (n.sqrt+1)).all (fun d => decide (d < 2 ∨ n % d ≠ 0))

lemma isPrime_iff (n : ℕ) : isPrime n = true ↔ n.Prime := by
  rw [Nat.prime_def_le_sqrt]
  simp only [isPrime,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range]
  constructor
  · rintro ⟨h,hh⟩;refine ⟨h,?_⟩
    intro d hd he dv
    exact ((hh d (by omega)).resolve_left (by omega)) (Nat.mod_eq_zero_of_dvd dv)
  · rintro ⟨h,hh⟩;refine ⟨h,?_⟩
    intro d hd;by_cases less : d < 2
    · exact Or.inl less
    · exact Or.inr (fun eq => hh d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero eq))

private def prefixAux : ℕ → ℕ
  | 0 => 0
  | n+1 => prefixAux n + if isPrime (val n) then 1 else 0

lemma prefix_eq (n : ℕ) : (actual 0 n).card = prefixAux n := by
  induction n with
  | zero => simp [actual,prefixAux]
  | succ n ih => simp only [actual_succ,ih,prefixAux,isPrime_iff]

theorem prefix_counts : OMA.S_mo_388795.C 1 66 = 17 ∧ OMA.S_mo_388795.C 1 74 = 19 ∧
    OMA.S_mo_388795.C 1 78 = 20 ∧ OMA.S_mo_388795.C 1 89 = 22 := by
  have calc66 : prefixAux 66 = 17 := by decide +kernel
  have calc74 : prefixAux 74 = 19 := by decide +kernel
  have calc78 : prefixAux 78 = 20 := by decide +kernel
  have calc89 : prefixAux 89 = 22 := by decide +kernel
  change OMA.S_mo_388795.C (0+1) (0+66) = _ ∧ OMA.S_mo_388795.C (0+1) (0+74) = _ ∧ OMA.S_mo_388795.C (0+1) (0+78) = _ ∧ OMA.S_mo_388795.C (0+1) (0+89) = _
  simp only [count_eq,prefix_eq,calc66,calc74,calc78,calc89,and_self]

end SolverB.Quad

namespace OMA.R_mo_388795_R3_H1_R1
open SolverB.Quad
open OMA.S_mo_388795

/-- Width 50 retains the two incoming residue classes. -/
def H1 : Prop := ∀ b : ℕ, 50 ≤ b → ((b+1)%1020=366 ∨ (b+1)%1020=606) →
  C (b+1) (b+50) ≤ C 1 50

/-- Only 33 of the 60 residues of b can violate the width-66 bound. -/
def H2 : Prop := ∀ b : ℕ, 63 ≤ b → b%60 ∈ r66 → C (b+1) (b+66) ≤ C 1 66

/-- Width 89 needs separate work in only 14 of the 60 residues. In the other
classes the wheel either bounds the whole window or transfers it to width 66. -/
def H3 : Prop := ∀ b : ℕ, 86 ≤ b → b%60 ∈ r89 → C (b+1) (b+89) ≤ C 1 89

theorem main : H1 → H2 → H3 → OMA.R_mo_388795_R3.H1 := by
  intro h50 h66 h89 b w hb hw mem hc
  obtain ⟨p66,p74,p78,p89⟩:=prefix_counts
  have bounded (a : ℕ) (ha : 63 ≤ a) : (actual a 66).card ≤ 17 := by
    apply cover66 (by omega)
    intro hr
    simpa only [count_eq a 66,p66] using h66 a ha hr
  simp only [Finset.mem_insert,Finset.mem_singleton] at mem
  rcases mem with h | h | h | h | h <;> subst w
  · exact h50 b hb (hc rfl)
  · rw [count_eq b 66,p66];exact bounded b (by omega)
  · rw [count_eq b 74,p74];apply cover74 hb;intro s _;exact bounded (b+s) (by omega)
  · rw [count_eq b 78,p78];apply cover78 hb;intro s _;exact bounded (b+s) (by omega)
  · rw [count_eq b 89,p89];apply cover89 hb
    · intro hr;simpa only [count_eq b 89,p89] using h89 b (by omega) hr
    · intro s _;exact bounded (b+s) (by omega)
end OMA.R_mo_388795_R3_H1_R1
