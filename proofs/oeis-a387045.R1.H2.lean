import OMAReductions.R_oeis_a387045_R1

-- Credit: @vincentkoc. The perturbation step is from @nixhound's reduction
-- of Jianqiang Zhao's non-MAC conjecture (arXiv:2505.06234).
-- See also Zhao, arXiv:2609.16081, Section 2 and Lemma 6.

namespace LatticeDiskPerturbation

private def site (p : ℤ × ℤ) : ℂ := ⟨p.1, p.2⟩

private lemma distance_squared (p : ℤ × ℤ) (c : ℂ) :
    dist (site p) c ^ 2 = ((p.1 : ℝ) - c.re)^2 + ((p.2 : ℝ) - c.im)^2 := by
  rw [Complex.dist_eq, Complex.sq_norm, Complex.normSq_apply]
  simp [site, pow_two]

/-- The horizontal coordinate is rational but not a half-integer. An irrational
vertical coordinate then separates every pair of lattice sites. -/
private lemma separate (a : ℚ) (b : ℝ) (hb : Irrational b)
    (ha : ∀ z : ℤ, 2 * (a : ℝ) ≠ z) :
    Function.Injective (fun p : ℤ × ℤ => dist (site p) (⟨a, b⟩ : ℂ)) := by
  rintro ⟨i,j⟩ ⟨u,v⟩ he
  have hh := congrArg (fun d : ℝ => d^2) he
  simp only [distance_squared] at hh
  change ((i : ℝ)-a)^2 + ((j : ℝ)-b)^2 =
    ((u : ℝ)-a)^2 + ((v : ℝ)-b)^2 at hh
  by_cases hj : j = v
  · subst v
    congr 1
    by_contra h
    have hne : (i:ℝ) - u ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h)
    have hprod : ((i:ℝ)-u) * ((i:ℝ)+u-2*a) = 0 := by linarith only [hh]
    have hz := (mul_eq_zero.mp hprod).resolve_left hne
    exact ha (i+u) (by push_cast; linarith)
  · exfalso
    apply hb
    refine ⟨(((i:ℚ)-a)^2 + (j:ℚ)^2 - ((u:ℚ)-a)^2 - (v:ℚ)^2) /
        (2*((j:ℚ)-v)), ?_⟩
    push_cast
    apply (div_eq_iff ?_).2
    · linarith only [hh]
    · exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr (by exact_mod_cast hj))

private lemma nearby (c : ℂ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℂ, dist C c < δ ∧ Function.Injective (fun p => dist (site p) C) := by
  let m := ⌊2*c.re⌋
  have hlo : (m:ℝ) ≤ 2*c.re := Int.floor_le _
  have hhi : 2*c.re < (m:ℝ)+1 := Int.lt_floor_add_one _
  obtain ⟨a, hxa, hax⟩ := exists_rat_btwn
    (show c.re < min (c.re+δ/2) (((m:ℝ)+1)/2) by
      exact lt_min (by linarith) (by linarith))
  obtain ⟨b,hb,hyb,hby⟩ := exists_irrational_btwn (show c.im < c.im+δ/2 by linarith)
  obtain ⟨haδ,ham⟩ := lt_min_iff.mp hax
  refine ⟨⟨a,b⟩, ?_, separate a b hb ?_⟩
  · rw [Complex.dist_eq]
    apply lt_of_le_of_lt (Complex.norm_le_abs_re_add_abs_im _)
    change |(a:ℝ)-c.re| + |b-c.im| < δ
    rw [abs_of_pos (sub_pos.mpr hxa), abs_of_pos (sub_pos.mpr hyb)]
    linarith
  · intro z hz
    have h1 : (m:ℝ) < z := by linarith
    have h2 : (z:ℝ) < ((m+1:ℤ):ℝ) := by push_cast; linarith
    have hmz : m < z := by exact_mod_cast h1
    have hzm : z < m+1 := by exact_mod_cast h2
    omega

private lemma finite_sites (c : ℂ) (R : ℝ) :
    {p : ℤ × ℤ | dist (site p) c ≤ R}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|c.re| + |c.im| + R)
  apply ((Set.finite_Icc (-(N:ℤ)) (N:ℤ)).prod (Set.finite_Icc (-(N:ℤ)) (N:ℤ))).subset
  intro p hp
  change dist (site p) c ≤ R at hp
  rw [Complex.dist_eq] at hp
  have hr := abs_le.mp ((Complex.abs_re_le_norm (site p-c)).trans hp)
  have hi := abs_le.mp ((Complex.abs_im_le_norm (site p-c)).trans hp)
  change -R ≤ (p.1:ℝ)-c.re ∧ (p.1:ℝ)-c.re ≤ R at hr
  change -R ≤ (p.2:ℝ)-c.im ∧ (p.2:ℝ)-c.im ≤ R at hi
  change (-(N:ℤ) ≤ p.1 ∧ p.1 ≤ N) ∧ (-(N:ℤ) ≤ p.2 ∧ p.2 ≤ N)
  have cr := abs_le.mp (le_refl |c.re|)
  have ci := abs_le.mp (le_refl |c.im|)
  constructor <;> constructor
  · exact_mod_cast (show -(N:ℝ) ≤ p.1 by linarith [abs_nonneg c.im])
  · exact_mod_cast (show (p.1:ℝ) ≤ N by linarith [abs_nonneg c.im])
  · exact_mod_cast (show -(N:ℝ) ≤ p.2 by linarith [abs_nonneg c.re])
  · exact_mod_cast (show (p.2:ℝ) ≤ N by linarith [abs_nonneg c.re])

private lemma exact_rank {α : Type*} (d : α → ℝ) (hd : Function.Injective d)
    (S : Finset α) (k : ℕ) (hk : k < S.card) :
    ∃ a ∈ S, (S.filter (fun x => d x < d a)).card = k := by
  classical
  induction S using Finset.induction_on_max_value d with
  | empty => simp at hk
  | insert a S ha hmax ih =>
    rw [Finset.card_insert_of_notMem ha] at hk
    by_cases h : k < S.card
    · obtain ⟨b,hb,he⟩ := ih h
      refine ⟨b, Finset.mem_insert_of_mem hb, ?_⟩
      simp [Finset.filter_insert, not_lt.mpr (hmax b hb), he]
    · have he : k = S.card := by omega
      refine ⟨a, Finset.mem_insert_self .., ?_⟩
      have hh : ∀ x ∈ S, d x < d a := by
        intro x hx
        exact lt_of_le_of_ne (hmax x hx) (fun e => ha (hd e ▸ hx))
      simp [Finset.filter_insert, Finset.filter_true_of_mem hh, he]


private lemma open_sites (c : ℂ) {s : ℝ} (hs : 0 < s) :
    {p : ℤ × ℤ | dist (site p) c < s} =
    {p : ℤ × ℤ | ((p.1:ℝ)-c.re)^2+((p.2:ℝ)-c.im)^2 < s^2} := by
  ext p
  simp only [Set.mem_ofPred_eq, ← distance_squared]
  exact (sq_lt_sq₀ dist_nonneg hs.le).symm

private lemma closed_sites (c : ℂ) {s : ℝ} (hs : 0 ≤ s) :
    {p : ℤ × ℤ | dist (site p) c ≤ s} =
    {p : ℤ × ℤ | ((p.1:ℝ)-c.re)^2+((p.2:ℝ)-c.im)^2 ≤ s^2} := by
  ext p
  simp only [Set.mem_ofPred_eq, ← distance_squared]
  exact (sq_le_sq₀ dist_nonneg hs).symm

end LatticeDiskPerturbation

open LatticeDiskPerturbation OMA.S_oeis_a387045

theorem OMA.solution : OMA.R_oeis_a387045_R1.H2 := by
  classical
  intro k x y r hr hinner hclosed t ht
  let c : ℂ := ⟨x,y⟩
  let u := (max t 0+r)/2
  have hmr : max t 0 < r := max_lt ht hr
  have hu : 0 < u := by dsimp [u]; linarith [le_max_right t (0:ℝ)]
  have htu : t < u := by dsimp [u]; linarith [le_max_left t (0:ℝ)]
  have hur : u < r := by dsimp [u]; linarith
  obtain ⟨C, hδ, hinj⟩ := nearby c (lt_min (sub_pos.mpr hur) (by norm_num : (0:ℝ) < 1))
  obtain ⟨hδr,hδone⟩ := lt_min_iff.mp hδ
  let d (p : ℤ × ℤ) := dist (site p) C
  let B := (finite_sites C (r+1)).toFinset
  have memB (p : ℤ × ℤ) : p ∈ B ↔ d p ≤ r+1 := Set.Finite.mem_toFinset _
  have hclosed' : k < Set.ncard {p : ℤ × ℤ | dist (site p) c ≤ r} := by
    rw [closed_sites c hr.le]
    exact hclosed
  have hcover : {p : ℤ × ℤ | dist (site p) c ≤ r} ⊆ (↑B : Set (ℤ × ℤ)) := by
    intro p hp
    apply (memB p).2
    calc
      dist (site p) C ≤ dist (site p) c + dist C c := dist_triangle_right _ _ _
      _ ≤ r+1 := add_le_add hp hδone.le
  have hkB : k < B.card := by
    simpa using hclosed'.trans_le (Set.ncard_le_ncard hcover B.finite_toSet)
  obtain ⟨p,hp,he⟩ := exact_rank d hinj B k hkB
  have hpR := (memB p).1 hp
  have hcount : Set.ncard {z : ℤ × ℤ | d z < d p} = k := by
    have hs : {z : ℤ × ℤ | d z < d p} =
        (↑(B.filter (fun z => d z < d p)) : Set (ℤ × ℤ)) := by
      ext z
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, memB]
      exact ⟨fun h => ⟨h.le.trans hpR,h⟩, And.right⟩
    rw [hs, Set.ncard_coe_finset]
    exact he
  have hlow : u < d p := by
    by_contra! h
    have hsub : {z : ℤ × ℤ | d z < d p} ⊆ {z | dist (site z) c < r} := by
      intro z hz
      calc
        dist (site z) c ≤ d z + dist C c := dist_triangle _ C _
        _ < r := by
          change d z < d p at hz
          linarith
    have hfin := (finite_sites c r).subset
      (show {z : ℤ × ℤ | dist (site z) c < r} ⊆ {z | dist (site z) c ≤ r} from
        fun z hh => (show dist (site z) c < r from hh).le)
    have hle := Set.ncard_le_ncard hsub hfin
    rw [hcount, open_sites c hr] at hle
    exact (not_le_of_gt hinner) hle
  have hpos := hu.trans hlow
  refine ⟨d p, ⟨hpos, C.re, C.im, ?_⟩, htu.trans hlow⟩
  unfold cnt
  rw [← open_sites C hpos]
  exact hcount
