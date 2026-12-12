import OMAReductions.R_Erdos340_erdos_340_R1

-- Reduction Erdos340.erdos_340.R1.H2.R2 of step Erdos340.erdos_340.R1.H2
-- Credit: @vovakirdan
/-!
## A 51-scale bound for the Mian–Chowla sequence and a gap reduction

Write F(x) for the number of terms in [1,x]. For every integer
N ≥ 8789062500000000 some t in [N,9N] satisfies
F(t) ≥ (53/50) (6t)^(1/3). The unconditional results six_percent
and nine_window precede both hypotheses.

The idea of counting triples above the cutoff comes from Yi Yu
(Zenodo 24720993 and 24802041) and the earlier discussion of this
step. Here a rank grid allows simultaneous disjoint charges for
positive terms in different bins. Even when the prefix is shorter
than the padded rank space, the deduction still applies. The grid
certificate is computed by kernel reduction.

At each improved scale, break the prefix into runs at gaps longer
than the square of its size. H1 bounds the number of runs. H2
bounds their total span. No control on the lengths of the long gaps
is assumed. The additive cover puts a bound on the entire interval
in terms of these two statistics. Both conditions are necessary,
and both remain open. The cube-root exponent has not been improved.
-/
namespace OMA.R_Erdos340_erdos_340_R1_H2_R2

open Finset

-- The oriented rejection lemma is by @Aranduil, based on the invariant
-- from @NoahPuckett-IO in PR 380.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2654f08725d4d8bdd14d3bf0dc7f245bdeae2969/proofs/Erdos340.erdos_340.R1.H2.R1.H1.lean#L12-L69 (via LTS Wiki)
private lemma greedy_rejection (x : ℕ) (hx : 1 ≤ x) (notmem : x ∉ Set.range greedySidon) :
    ∃ c ∈ Set.range greedySidon, ∃ a ∈ Set.range greedySidon, ∃ b ∈ Set.range greedySidon,
      1 ≤ c ∧ c<a ∧ a≤b ∧ b<x ∧ x+c=a+b := by
  let A (k : ℕ) := (greedySidon.aux k).1.1
  let g := greedySidon
  have inv (k : ℕ) : g k ∈ A k ∧ (∀ a ∈ A k, 1 ≤ a ∧ a ≤ g k) ∧
      (A k : Set ℕ) ⊆ Set.range g ∧ k+1 ≤ g k ∧
      (∀ y : ℕ, 1 ≤ y → y < g k → y ∉ A k →
        ∃ c ∈ A k, ∃ a ∈ A k, ∃ b ∈ A k, c<a ∧ a≤b ∧ b<y ∧ y+c=a+b) := by
    induction k with
    | zero =>
      simp [A,g,greedySidon,greedySidon.aux]
      exact ⟨⟨0,rfl⟩,fun _ _ _ => by omega⟩
    | succ k ih =>
      obtain ⟨hm,bound,sub,growth,reject⟩ := ih
      have ne : (A k).Nonempty := ⟨g k,hm⟩
      have max : (A k).max' ne = g k := le_antisymm (max'_le _ _ _ fun a ha => (bound a ha).2) (le_max' _ _ hm)
      have next : A (k+1)=A k ∪ {g (k+1)} := rfl
      let s := greedySidon.go (A k) (greedySidon.aux k).1.2 (g k+1)
      have gs : g (k+1)=s.val := by
        change (greedySidon.go _ _ (if h : (A k).Nonempty then (A k).max' h + 1 else g k)).1 = _
        rw [dif_pos ne,max]
      have go := s.property
      rw [←gs] at go
      have incl {d : ℕ} (h : d ∈ A k) : d ∈ A (k+1) := by rw [next]; exact mem_union_left _ h
      refine ⟨by rw [next]; simp,?_,?_,by omega,?_⟩
      · intro a ha
        rw [next,mem_union,mem_singleton] at ha
        rcases ha with ha|rfl
        · have := bound a ha; omega
        · omega
      · intro a ha
        change a ∈ A (k+1) at ha
        rw [next,mem_union,mem_singleton] at ha
        exact ha.elim (fun h => sub h) (fun h => ⟨k+1,h.symm⟩)
      · intro y hy low miss
        have miss0 : y ∉ A k := fun h => miss (incl h)
        rcases lt_or_ge y (g k) with earlier|later
        · obtain ⟨c,hc,a,ha,b,hb,order⟩ := reject y hy earlier miss0
          exact ⟨c,incl hc,a,incl ha,b,incl hb,order⟩
        · have later' : g k+1 ≤ y := lt_of_le_of_ne later (fun h => miss0 (h ▸ hm))
          have invalid : ¬ IsSidon ((A k : Set ℕ) ∪ {y}) := by
            intro ok
            simp only [gs,s,greedySidon.go,dif_pos ne] at low
            exact Nat.find_min _ low ⟨later',miss0,by simpa using ok⟩
          rw [Set.IsSidon.insert (greedySidon.aux k).1.2] at invalid
          push Not at invalid
          obtain ⟨_,c,hc,a,ha,h⟩ := invalid
          have cl := bound c hc
          have al := bound a ha
          obtain ⟨b,hb,eq⟩ := h (by omega)
          have bl := bound b hb
          rcases le_total a b with hab|hba
          · exact ⟨c,incl hc,a,incl ha,b,incl hb,by omega,hab,by omega,eq⟩
          · exact ⟨c,incl hc,b,incl hb,a,incl ha,by omega,hba,by omega,by omega⟩
  obtain ⟨_,bound,sub,large,reject⟩ := inv x
  obtain ⟨c,hc,a,ha,b,hb,ord⟩ := reject x hx (by omega) (fun h => notmem (sub h))
  exact ⟨c,sub hc,a,sub ha,b,sub hb,(bound c hc).1,ord⟩


private lemma triangle_budget (M : ℕ) :
    6 * (M + ∑ a ∈ range M, ∑ b ∈ range M, if a ≤ b then a else 0) = M^3 + 5*M := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_comm] at ih
    rw [sum_comm,sum_range_succ]
    have same : (∑ b ∈ range M, ∑ a ∈ range (M+1), if a ≤ b then a else 0) =
        ∑ b ∈ range M, ∑ a ∈ range M, if a ≤ b then a else 0 := by
      apply sum_congr rfl
      intro b hb
      rw [sum_range_succ, if_neg (mem_range.mp hb).not_ge,add_zero]
    have last : (∑ a ∈ range (M+1), if a ≤ M then a else 0) = ∑ a ∈ range (M+1), a := by
      apply sum_congr rfl
      exact fun _ ha => if_pos (Nat.le_of_lt_succ (mem_range.mp ha))
    rw [same,last]
    have twice := sum_range_id_mul_two (M+1)
    rw [Nat.add_sub_cancel] at twice
    nlinarith only [ih,twice]

/-- Pad to any rank bound M, charging excluded initial segments
of the negative ranks separately for each ordered pair. -/
private theorem budget (N M : ℕ) (D : ℕ → ℕ → ℕ)
    (size : (Set.range greedySidon ∩ Set.Icc 1 N).ncard ≤ M)
    (cap : ∀ a < M, ∀ b < M, D a b ≤ if a ≤ b then a else 0)
    (loss : let F := fun x => (Set.range greedySidon ∩ Set.Icc 1 x).ncard
       ∀ a b c : ℕ, a ∈ Set.range greedySidon → b ∈ Set.range greedySidon →
       c ∈ Set.range greedySidon → 1 ≤ c → c < a → a ≤ b → b ≤ N → a+b ≤ N+c →
       D (F a-1) (F b-1) ≤ F c-1) :
    6*N + 6*(∑ a ∈ range M, ∑ b ∈ range M, D a b) ≤ M^3 + 5*M := by
  classical
  let A := Set.range greedySidon
  let T (x : ℕ) := A ∩ Set.Icc 1 x
  let F (x : ℕ) := (T x).ncard
  let ρ (x : ℕ) := F x - 1
  have fin (x : ℕ) : (T x).Finite := (Set.finite_Icc 1 x).subset Set.inter_subset_right
  have mono : Monotone F := fun x y h =>
    Set.ncard_le_ncard (Set.inter_subset_inter_right A (Set.Icc_subset_Icc_right h)) (fin y)
  have strict {x y : ℕ} (h : x < y) (hy : y ∈ A) :
      F x < F y := by
    refine Set.ncard_lt_ncard ⟨Set.inter_subset_inter_right A (Set.Icc_subset_Icc_right h.le),?_⟩ (fin y)
    intro sub
    exact h.not_ge (sub (show y ∈ T y from ⟨hy,by omega,le_rfl⟩)).2.2
  have ord {x y : ℕ} (h : x < y) (hx : x ∈ T N) (hy : y ∈ T N) : ρ x < ρ y := by
    have low : 0 < F x := lt_of_le_of_lt (Nat.zero_le (F 0)) (strict (by have := hx.2.1; omega) hx.1)
    have lt := strict h hy.1
    unfold ρ
    omega
  have inj : Set.InjOn ρ (T N) := by
    intro x hx y hy eq
    rcases lt_trichotomy x y with h|h|h
    · exact ((ord h hx hy).ne eq).elim
    · exact h
    exact ((ord h hy hx).ne eq.symm).elim
  let v := Function.invFunOn ρ (T N)
  have decode {x : ℕ} (hx : x ∈ T N) : v (ρ x) = x := inj.leftInvOn_invFunOn hx
  have bound {x : ℕ} (hx : x ∈ T N) : ρ x < M := by
    have high : F x ≤ M := (mono hx.2.2).trans size
    have low : F 0 < F x := strict (by have := hx.2.1; omega) hx.1
    unfold ρ
    omega
  let B : Finset (Σ _ : ℕ, Σ _ : ℕ, ℕ) :=
    (range M).sigma (fun a => (range M).sigma (fun b => Ico (D a b) (if a ≤ b then a else 0)))
  let value := fun t : (Σ _ : ℕ, Σ _ : ℕ, ℕ) => v t.1 + v t.2.1 - v t.2.2
  have cover : Icc 1 N ⊆ (range M).image v ∪ B.image value := by
    intro x hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp hx
    by_cases accept : x ∈ A
    · have h : x ∈ T N := ⟨accept,lo,hi⟩
      exact mem_union_left _ (mem_image.mpr ⟨ρ x,mem_range.mpr (bound h),decode h⟩)
    obtain ⟨c,hc,a,ha,b,hb,cl,ca,ab,bx,eq⟩ := greedy_rejection x lo accept
    have cN : c ∈ T N := ⟨hc,cl,by omega⟩
    have aN : a ∈ T N := ⟨ha,by omega,by omega⟩
    have bN : b ∈ T N := ⟨hb,by omega,by omega⟩
    have rab : ρ a ≤ ρ b := Nat.sub_le_sub_right (mono ab) _
    have key : D (ρ a) (ρ b) ≤ ρ c := loss a b c ha hb hc cl ca ab (by omega) (by omega)
    refine mem_union_right _ (mem_image.mpr ⟨⟨ρ a,ρ b,ρ c⟩,?_,?_⟩)
    · simp only [B, mem_sigma,mem_range,mem_Ico,if_pos rab]
      exact ⟨bound aN,bound bN,key,ord ca cN aN⟩
    · dsimp only [value]
      rw [decode aN,decode bN,decode cN]
      omega
  have card : N ≤ M + B.card := by
    have h := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add card_image_le card_image_le))
    simpa using h
  have count : B.card + (∑ a ∈ range M, ∑ b ∈ range M, D a b) =
      ∑ a ∈ range M, ∑ b ∈ range M, if a ≤ b then a else 0 := by
    simp only [B,card_sigma,Nat.card_Ico]
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro b hb
    exact Nat.sub_add_cancel (cap _ (mem_range.mp ha) _ (mem_range.mp hb))
  rw [← triangle_budget]
  omega

private lemma cubic (N : ℕ) :
    let m := (Set.range greedySidon ∩ Set.Icc 1 N).ncard
    6*N ≤ m^3 + 5*m := by
  intro m
  have h := budget N m (fun _ _ => 0) le_rfl (by intros; omega) (by intro F; intros; omega)
  simpa only [sum_const_zero,mul_zero,add_zero] using h

/-- Prefix lower bound at a cubic grid point, with no error term. -/
private lemma forced (k : ℕ) :
    300*k ≤ (Set.range greedySidon ∩ Set.Icc 1 (36*(50*k)^3)).ncard := by
  let m := (Set.range greedySidon ∩ Set.Icc 1 (36*(50*k)^3)).ncard
  have h : 6*(36*(50*k)^3) ≤ m^3 + 5*m := cubic _
  change 300*k ≤ m
  by_contra! less
  have le : m^3 ≤ (300*k-1)^3 := Nat.pow_le_pow_left (by omega) _
  have kp : 0 < k := by omega
  have minus : 300*k = 300*k-1+1 := by omega
  have gap : (300*k)^3 = ((300*k-1)+1)^3 := congrArg (·^3) minus
  nlinarith [show 1 ≤ 300*k-1 by omega,show m ≤ 300*k-1 by omega,
    Nat.mul_le_mul_right (300*k-1) (show 1 ≤ 300*k-1 by omega)]

private lemma group_sum (w L : ℕ) (hw : 0 < w) (g : ℕ → ℕ) :
    (∑ a ∈ range (L*w), g (a/w)) = w * ∑ i ∈ range L, g i := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Nat.succ_mul, sum_range_add,ih,sum_range_succ,mul_add]
    congr 1
    have eq (a : ℕ) (ha : a ∈ range w) : (L*w+a)/w = L := by
      rw [mul_comm L, Nat.mul_add_div hw, Nat.div_eq_of_lt (mem_range.mp ha), add_zero]
    exact (sum_congr rfl fun a ha => congrArg g (eq a ha)).trans (by simp)

private lemma group_square (w L : ℕ) (hw : 0 < w) (g : ℕ → ℕ → ℕ) :
    (∑ a ∈ range (L*w), ∑ b ∈ range (L*w), g (a/w) (b/w)) =
      w^2 * ∑ i ∈ range L, ∑ j ∈ range L, g i j := by
  rw [group_sum w L hw (fun i => ∑ b ∈ range (L*w), g i (b/w))]
  simp_rw [group_sum w L hw]
  rw [← mul_sum, ← mul_assoc, sq]

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
private lemma chart :
    ∃ D : ℕ → ℕ → ℕ, (∑ i ∈ range 100, ∑ j ∈ range 100, D i j) = 29163 ∧
      ∀ i < 100, ∀ j < 100, 0 < D i j →
        50 ≤ i ∧ i < j ∧ D i j ≤ i ∧ 100^3 + (D i j)^3 ≤ i^3 + j^3 := by
  let D (i j : ℕ) := if 50 ≤ i ∧ i < j then Nat.nthRoot 3 (i^3 + j^3 - 100^3) else 0
  have ok : ∀ i j : Fin 100, 0 < D i j →
        50 ≤ i.val ∧ i.val < j.val ∧ D i j ≤ i.val ∧
        100^3 + (D i j)^3 ≤ i.val^3 + j.val^3 := by
    dsimp only [D]
    decide +kernel
  exact ⟨D,by dsimp only [D]; decide +kernel,fun i hi j hj => ok ⟨i,hi⟩ ⟨j,hj⟩⟩

/-- On every grid of 51 cubic cutoffs, contained in one interval [x,8x],
the prefix exceeds the classical cube-root benchmark by at least 6 percent
at one of the cutoffs. The statement is entirely integral: the cube root
of 6 times the cutoff is exactly 300*i*r. -/
theorem six_percent (r : ℕ) (hr : 0 < r) :
    ∃ i : ℕ, 50 ≤ i ∧ i ≤ 100 ∧
      318*i*r ≤ (Set.range greedySidon ∩ Set.Icc 1 (36*(50*(i*r))^3)).ncard := by
  classical
  let w := 318*r
  let X (i : ℕ) := 36*(50*(i*r))^3
  let T (x : ℕ) := Set.range greedySidon ∩ Set.Icc 1 x
  let F (x : ℕ) := (T x).ncard
  have hw : 0 < w := by unfold w; omega
  have fin (x : ℕ) : (T x).Finite := (Set.finite_Icc 1 x).subset Set.inter_subset_right
  have mono : Monotone F := fun _ y h =>
    Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc_right h)) (fin y)
  by_contra! no
  have upper (i : ℕ) (lo : 50 ≤ i) (hi : i ≤ 100) : F (X i) < i*w := by
    rw [show i*w = 318*i*r by unfold w;ring]
    exact no i lo hi
  obtain ⟨D,total,chart_ok⟩ := chart
  let B (a b : ℕ) := D (a/w) (b/w) * (300*r)
  have inspect {a b : ℕ} (ha : a < 100*w) (hb : b < 100*w) (h : 0 < B a b) :
      50 ≤ a/w ∧ a/w < b/w ∧ D (a/w) (b/w) ≤ a/w ∧
        100^3 + (D (a/w) (b/w))^3 ≤ (a/w)^3 + (b/w)^3 :=
    chart_ok _ ((Nat.div_lt_iff_lt_mul hw).mpr ha) _ ((Nat.div_lt_iff_lt_mul hw).mpr hb)
      (Nat.pos_of_mul_pos_right h)
  have cap (a : ℕ) (ha : a < 100*w) (b : ℕ) (hb : b < 100*w) :
      B a b ≤ if a ≤ b then a else 0 := by
    by_cases h : 0 < B a b
    · obtain ⟨_,lt,le,_⟩ := inspect ha hb h
      have ab : a ≤ b := by
        by_contra! gt
        exact lt.not_ge (Nat.div_le_div_right gt.le)
      rw [if_pos ab]
      exact (Nat.mul_le_mul le (show 300*r ≤ w by unfold w; omega)).trans (Nat.div_mul_le_self a w)
    rw [Nat.eq_zero_of_not_pos h]
    exact Nat.zero_le _
  have loss (a b c : ℕ) (_ : a ∈ Set.range greedySidon) (_ : b ∈ Set.range greedySidon)
      (hc : c ∈ Set.range greedySidon) (cl : 1 ≤ c) (ca : c < a) (ab : a ≤ b)
      (hi : b ≤ X 100) (sum : a+b ≤ X 100+c) : B (F a-1) (F b-1) ≤ F c-1 := by
    by_contra! low
    have ub := upper 100 (by decide) le_rfl
    have hb := mono hi
    have ha := mono ab
    obtain ⟨lo,lt,_,ineq⟩ := inspect
      (show F a-1 < 100*w by omega) (show F b-1 < 100*w by omega)
      (lt_of_le_of_lt (Nat.zero_le _) low)
    let i := (F a-1)/w
    let j := (F b-1)/w
    have j100 : j < 100 := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
    have ij : i < j := lt
    have l : X i < a := by
      by_contra! bad
      have u := upper i lo (by omega)
      exact (lt_of_le_of_lt (mono bad) u).not_ge ((Nat.div_mul_le_self (F a-1) w).trans (by omega))
    have u : X j < b := by
      by_contra! bad
      have v := upper j (lo.trans ij.le) j100.le
      exact (lt_of_le_of_lt (mono bad) v).not_ge ((Nat.div_mul_le_self (F b-1) w).trans (by omega))
    have csmall : c ≤ X (D i j) := by
      by_contra! big
      have inc : F (X (D i j)) < F c := by
        refine Set.ncard_lt_ncard
          ⟨Set.inter_subset_inter_right _ (Set.Icc_subset_Icc_right big.le),?_⟩ (fin c)
        intro sub
        exact big.not_ge (sub (show c ∈ T c from ⟨hc,cl,le_rfl⟩)).2.2
      have f : D i j * (300*r) ≤ F (X (D i j)) := by
        rw [show D i j * (300*r) = 300*(D i j*r) by ring]
        exact forced _
      change F c-1 < D i j * (300*r) at low
      omega
    have out : X 100 + X (D i j) ≤ X i + X j := by
      have line : 100^3 + D i j ^ 3 ≤ i^3 + j^3 := ineq
      calc
        X 100 + X (D i j) = 36*(50*r)^3 * (100^3 + D i j^3) := by unfold X; ring
        _ ≤ 36*(50*r)^3 * (i^3 + j^3) := Nat.mul_le_mul_left _ line
        _ = X i + X j := by unfold X; ring
    omega
  have count := budget (X 100) (100*w) B (upper 100 (by decide) le_rfl).le cap loss
  have totalB : (∑ a ∈ range (100*w), ∑ b ∈ range (100*w), B a b) =
      w^2 * (29163 * (300*r)) := by
    have h := group_square w 100 hw (fun i j => D i j * (300*r))
    simp only [← sum_mul,total] at h
    simpa only [B,← sum_mul] using h
  rw [totalB] at count
  unfold X w at count
  have big := Nat.le_self_pow (by decide : 3 ≠ 0) r
  nlinarith only [big,hr,count]

/-- In particular, every sufficiently large interval [N,9N] contains
a scale where the ratio to (6t)^(1/3) is at least 53/50. -/
theorem nine_window (N : ℕ) (hN : 36*(50*(50*25))^3 ≤ N) :
    ∃ t : ℕ, N ≤ t ∧ t ≤ 9*N ∧
      53^3 * (6*t) ≤ 50^3 * (Set.range greedySidon ∩ Set.Icc 1 t).ncard ^ 3 := by
  let X (r : ℕ) := 36*(50*(50*r))^3
  have grow (r : ℕ) : r ≤ X r := (Nat.le_self_pow (by decide : 3 ≠ 0) r).trans
    (by unfold X; nlinarith only [Nat.zero_le (r^3)])
  have h : ∃ r : ℕ, N ≤ X r := ⟨N,grow _⟩
  let r := Nat.find h
  have lo : N ≤ X r := Nat.find_spec h
  have rp : 0 < r := by
    by_contra! hle
    rw [show r = 0 by omega] at lo
    simp [X] at lo
    omega
  have shift : 8*(X r) ≤ 9*N := by
    have old : X (r-1) < N := lt_of_not_ge (Nat.find_min h (show r-1 < r by omega))
    by_cases large : 26 ≤ r
    · obtain ⟨q,hq⟩ := Nat.exists_eq_add_of_le large
      rw [hq,show 26+q-1=25+q by omega] at old
      rw [hq]
      unfold X at *
      nlinarith only [old,Nat.zero_le q,Nat.zero_le (q^2),Nat.zero_le (q^3)]
    · have b : X r ≤ X 25 := by
        unfold X
        have h25 : r ≤ 25 := by omega
        gcongr
      change X 25 ≤ N at hN
      omega
  obtain ⟨i,il,iu,freq⟩ := six_percent r rp
  let t := 36*(50*(i*r))^3
  have low : X r ≤ t := by unfold X t; gcongr
  have high : t ≤ 8*X r := by
    calc
      t ≤ 36*(50*(100*r))^3 := by unfold t; gcongr
      _ = 8*X r := by unfold X; ring
  refine ⟨t,lo.trans low,high.trans shift,?_⟩
  calc
    53^3 * (6*t) = 50^3 * (318*i*r)^3 := by unfold t; ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left freq _)

/-- Group a finite greedy prefix into runs. A new run starts
after a gap strictly longer than D. W is the union of all half-open
intervals spanned by short gaps. Overlap does not count twice. -/
theorem runs (N D : ℕ) (A : Finset ℕ)
    (mem : ∀ x, x ∈ A ↔ x ∈ Set.range greedySidon ∧ 1 ≤ x ∧ x ≤ N) :
    let S := A.filter fun a => ∀ b ∈ A, b < a → b+D < a
    let W := (Icc 1 N).filter fun x =>
      ∃ a ∈ A, ∃ b ∈ A, a ≤ x ∧ x < b ∧ b ≤ a+D
    N ≤ S.card^3 * (3*W.card+1) := by
  intro S W
  have locate (a : ℕ) (ha : a ∈ A) :
      ∃ s ∈ S, s ≤ a ∧ a ≤ s + W.card := by
    let B := S.filter (· ≤ a)
    have ne : B.Nonempty := by
      have someA : A.Nonempty := ⟨a,ha⟩
      refine ⟨A.min' someA,mem_filter.mpr ⟨?_,min'_le _ _ ha⟩⟩
      exact mem_filter.mpr ⟨min'_mem _ _,fun b hb lt => ((min'_le _ _ hb).not_gt lt).elim⟩
    let s := B.max' ne
    obtain ⟨hs,sa⟩ := mem_filter.mp (show s ∈ B from max'_mem _ _)
    have low := ((mem s).mp (mem_filter.mp hs).1).2.1
    have high := ((mem a).mp ha).2.2
    have sub : Ico s a ⊆ W := by
      intro x hx
      obtain ⟨sx,xa⟩ := mem_Ico.mp hx
      let C := A.filter (x < ·)
      have someC : C.Nonempty := ⟨a,mem_filter.mpr ⟨ha,xa⟩⟩
      let c := C.min' someC
      obtain ⟨hc,xc⟩ := mem_filter.mp (show c ∈ C from min'_mem _ _)
      have ca : c ≤ a := min'_le C a (mem_filter.mpr ⟨ha,xa⟩)
      have miss : ¬ ∀ b ∈ A, b < c → b+D < c := by
        intro h
        have hB : c ∈ B := mem_filter.mpr ⟨mem_filter.mpr ⟨hc,h⟩,ca⟩
        exact (show c ≤ s from le_max' B c hB).not_gt (sx.trans_lt xc)
      push Not at miss
      obtain ⟨b,hb,bc,short⟩ := miss
      have bx : b ≤ x := by
        by_contra! h
        exact (show c ≤ b from min'_le C b (mem_filter.mpr ⟨hb,h⟩)).not_gt bc
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,b,hb,c,hc,bx,xc,short⟩
    have h := card_le_card sub
    rw [Nat.card_Ico] at h
    exact ⟨s,hs,sa,by omega⟩
  let value := fun p : ℕ × ℕ × ℕ × ℕ => p.1 + p.2.1 + p.2.2.2 - (p.2.2.1 + W.card)
  have cover : Icc 1 N ⊆ (S ×ˢ S ×ˢ S ×ˢ range (3*W.card+1)).image value := by
    intro x hx
    obtain ⟨lo,hi⟩ := mem_Icc.mp hx
    have hit : ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, x+c=a+b := by
      by_cases accept : x ∈ Set.range greedySidon
      · have incl := (mem x).mpr ⟨accept,lo,hi⟩
        exact ⟨x,incl,x,incl,x,incl,rfl⟩
      obtain ⟨c,hc,a,ha,b,hb,cl,ca,ab,bx,eq⟩ := greedy_rejection x lo accept
      exact ⟨a,(mem a).mpr ⟨ha,by omega,by omega⟩,
        b,(mem b).mpr ⟨hb,by omega,by omega⟩,c,(mem c).mpr ⟨hc,cl,by omega⟩,eq⟩
    obtain ⟨a,ha,b,hb,c,hc,eq⟩ := hit
    obtain ⟨u,hu,ua,au⟩ := locate a ha
    obtain ⟨v,hv,vb,bv⟩ := locate b hb
    obtain ⟨w,hw,wc,cw⟩ := locate c hc
    let δ := (a-u)+(b-v)+(w+W.card-c)
    refine mem_image.mpr ⟨(u,v,w,δ),?_,?_⟩
    · simp only [mem_product,mem_range]
      exact ⟨hu,hv,hw,by unfold δ; omega⟩
    · dsimp only [value,δ]
      omega
  have card := (card_le_card cover).trans card_image_le
  rw [Nat.card_Icc,Nat.add_sub_cancel,card_product,card_product,card_product,card_range] at card
  exact card.trans_eq (by ring)

/-- There is room for disjoint translates of a D-term interval at
the start of each run, even if a last gap extends past N. -/
private lemma packing (N D : ℕ) (A : Finset ℕ) (bound : ∀ x ∈ A, x ≤ N) :
    let S := A.filter fun a => ∀ b ∈ A, b < a → b+D < a
    S.card * D ≤ N+D := by
  intro S
  let f : ℕ × ℕ → ℕ := fun p => p.1+p.2
  have inj : Set.InjOn f (↑(S ×ˢ range D) : Set (ℕ × ℕ)) := by
    rintro ⟨a,u⟩ ha ⟨b,v⟩ hb eq
    simp only [mem_coe,mem_product,mem_filter,mem_range,S] at ha hb
    change a+u=b+v at eq
    rcases lt_trichotomy a b with h|h|h
    · have := hb.1.2 a ha.1.1 h
      omega
    · exact Prod.ext h (by dsimp; omega)
    have := ha.1.2 b hb.1.1 h
    omega
  have sub : (S ×ˢ range D).image f ⊆ range (N+D) := by
    intro n h
    obtain ⟨⟨a,u⟩,mem,rfl⟩ := mem_image.mp h
    simp only [mem_product,mem_filter,mem_range,S] at mem
    exact mem_range.mpr (Nat.add_lt_add_of_le_of_lt (bound a mem.1.1) mem.2)
  have h := card_le_card sub
  rwa [card_image_of_injOn inj,card_product,card_range,card_range] at h

/-- Count the starts of runs, with no bound on the sizes of long gaps.
Only scales beating the cube-root benchmark by six percent are tested. -/
def H1 : Prop :=
  ∀ j : ℕ, ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ N ≥ N₀, ∀ A : Finset ℕ,
    (∀ x, x ∈ A ↔ x ∈ Set.range greedySidon ∧ 1 ≤ x ∧ x ≤ N) →
    53^3 * (6*N) ≤ 50^3 * A.card^3 →
    let S := A.filter fun a => ∀ b ∈ A, b < a → b+A.card^2 < a
    S.card^(3*j) ≤ C * A.card

/-- Total length spanned by short gaps, with no bound on the number
of long gaps. Sums of gap lengths are measured by their union. -/
def H2 : Prop :=
  ∀ j : ℕ, ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ N ≥ N₀, ∀ A : Finset ℕ,
    (∀ x, x ∈ A ↔ x ∈ Set.range greedySidon ∧ 1 ≤ x ∧ x ≤ N) →
    53^3 * (6*N) ≤ 50^3 * A.card^3 →
    let W := (Icc 1 N).filter fun x =>
      ∃ a ∈ A, ∃ b ∈ A, a ≤ x ∧ x < b ∧ b ≤ a+A.card^2
    (3*W.card+1)^j ≤ C * A.card^(2*j+1)

theorem main : H1 → H2 → OMA.R_Erdos340_erdos_340_R1.H2 := by
  intro sparse width j
  obtain ⟨C,u,cp,hs⟩ := sparse j
  obtain ⟨D,v,dp,hw⟩ := width j
  refine ⟨18^j*C*D,9*(36*(50*(50*25))^3+u+v),by
    have cp' : 0 < C := cp
    have dp' : 0 < D := dp
    exact Nat.one_le_iff_ne_zero.mpr (by positivity),?_⟩
  intro n hn
  obtain ⟨N,lo,hi,good⟩ := nine_window (n/9) (by omega)
  have cut : N ≤ n := by omega
  have cmp : n ≤ 18*N := by omega
  let T := Set.range greedySidon ∩ Set.Icc 1 N
  let A := ((Set.finite_Icc 1 N).subset (show T ⊆ Set.Icc 1 N from Set.inter_subset_right)).toFinset
  have mem (x : ℕ) : x ∈ A ↔ x ∈ Set.range greedySidon ∧ 1 ≤ x ∧ x ≤ N := by simp [A,T]
  have size : A.card = T.ncard := by simp [A]
  have better : 53^3*(6*N) ≤ 50^3*A.card^3 := by rw [size]; exact good
  let S := A.filter fun a => ∀ b ∈ A, b < a → b+A.card^2 < a
  let W := (Icc 1 N).filter fun x =>
    ∃ a ∈ A, ∃ b ∈ A, a ≤ x ∧ x < b ∧ b ≤ a+A.card^2
  have charge : N ≤ S.card^3 * (3*W.card+1) := runs N (A.card^2) A mem
  have s : S.card^(3*j) ≤ C*A.card := hs N (by omega) A mem better
  have w : (3*W.card+1)^j ≤ D*A.card^(2*j+1) := hw N (by omega) A mem better
  have grow : A.card ≤ (Set.range greedySidon ∩ Set.Icc 1 n).ncard := by
    rw [size]
    exact Set.ncard_le_ncard (Set.inter_subset_inter_right _ (Set.Icc_subset_Icc_right cut))
      ((Set.finite_Icc 1 n).subset Set.inter_subset_right)
  calc
    n^j ≤ (18 * (S.card^3 * (3*W.card+1)))^j :=
      Nat.pow_le_pow_left (cmp.trans (Nat.mul_le_mul_left _ charge)) _
    _ = 18^j * (S.card^(3*j) * (3*W.card+1)^j) := by rw [mul_pow,mul_pow,pow_mul]
    _ ≤ 18^j * ((C*A.card)*(D*A.card^(2*j+1))) := Nat.mul_le_mul_left _ (Nat.mul_le_mul s w)
    _ = 18^j*C*D * A.card^(2*j+2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left grow _)

private lemma half_bound (h : OMA.R_Erdos340_erdos_340_R1.H2) (j : ℕ) :
    ∃ C N₀ : ℕ, 1 ≤ C ∧ ∀ N ≥ N₀, ∀ A : Finset ℕ,
      (∀ x, x ∈ A ↔ x ∈ Set.range greedySidon ∧ 1 ≤ x ∧ x ≤ N) →
      N^j ≤ C * A.card^(2*j+1) := by
  obtain ⟨C,N₀,cp,bound⟩ := h (2*j)
  refine ⟨C,N₀,cp,?_⟩
  intro N hn A mem
  have eq : Set.range greedySidon ∩ Set.Icc 1 N = (A : Set ℕ) := by
    ext x; exact (mem x).symm
  have b := bound N hn
  rw [eq, Set.ncard_coe_finset] at b
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    (N^j)^2 = N^(2*j) := by rw [← pow_mul,mul_comm j]
    _ ≤ _ := b
    _ ≤ C^2 * A.card^(2*(2*j)+2) := Nat.mul_le_mul_right _ (Nat.le_self_pow (by decide) _)
    _ = (C*A.card^(2*j+1))^2 := by ring

/-- The gap conditions are necessary too, even without the restriction
to improved scales. In particular there is no hidden stronger conjecture. -/
theorem necessary (h : OMA.R_Erdos340_erdos_340_R1.H2) : H1 ∧ H2 := by
  constructor
  · intro j
    obtain ⟨C,N₀,cp,bound⟩ := half_bound h (3*j)
    refine ⟨2^(3*j)*C,N₀+1,Nat.one_le_iff_ne_zero.mpr (by have : 0 < C := cp; positivity),?_⟩
    intro N hn A mem _ S
    have pos : 0 < A.card := card_pos.mpr
      ⟨1,(mem _).mpr ⟨⟨0,rfl⟩,le_rfl,by omega⟩⟩
    have pk : S.card * A.card^2 ≤ N+A.card^2 :=
      packing N _ A (fun x hx => ((mem x).mp hx).2.2)
    have b : (max N (A.card^2))^(3*j) ≤ C * A.card^(2*(3*j)+1) := by
      rcases le_total N (A.card^2) with le|le
      · rw [max_eq_right le,← pow_mul]
        exact (Nat.pow_le_pow_right pos (by omega : 2*(3*j) ≤ 2*(3*j)+1)).trans
          (Nat.le_mul_of_pos_left _ cp)
      rw [max_eq_left le]
      exact bound N (by omega) A mem
    apply Nat.le_of_mul_le_mul_right _ (pow_pos pos (2*(3*j)))
    calc
      S.card^(3*j) * A.card^(2*(3*j)) = (S.card * A.card^2)^(3*j) := by rw [mul_pow,← pow_mul]
      _ ≤ (2 * max N (A.card^2))^(3*j) := Nat.pow_le_pow_left (pk.trans (by omega)) _
      _ = 2^(3*j) * (max N (A.card^2))^(3*j) := mul_pow _ _ _
      _ ≤ 2^(3*j) * (C * A.card^(2*(3*j)+1)) := Nat.mul_le_mul_left _ b
      _ = _ := by ring
  · intro j
    obtain ⟨C,N₀,cp,bound⟩ := half_bound h j
    refine ⟨4^j*C,N₀+1,Nat.one_le_iff_ne_zero.mpr (by have : 0 < C := cp; positivity),?_⟩
    intro N hn A mem _ W
    have len : W.card ≤ N := by
      have sub : W ⊆ Icc 1 N := filter_subset _ _
      simpa using card_le_card sub
    calc
      (3*W.card+1)^j ≤ (4*N)^j := Nat.pow_le_pow_left (by omega) _
      _ = 4^j * N^j := mul_pow _ _ _
      _ ≤ 4^j * (C*A.card^(2*j+1)) := Nat.mul_le_mul_left _ (bound N (by omega) A mem)
      _ = _ := by ring

end OMA.R_Erdos340_erdos_340_R1_H2_R2
