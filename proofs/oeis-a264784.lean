import OMAStatements.S_oeis_a264784
import Mathlib

namespace OMA.A264784Proof
open OMA.S_oeis_a264784
open DyckStep

private theorem be (x : ℕ) : b (2*x) = 2*b x := by
  rcases x with _ | x
  · simp [b]
  · rw [show 2 * (x+1) = 2*x+2 by omega, b]
    split <;> (try congr 2) <;> omega

private theorem bo (x : ℕ) (h : 0 < x) : b (2*x+1) = b x / 2 := by
  rw [show 2*x+1 = (2*x-1)+2 by omega, b]
  split <;> (try congr 2) <;> omega

private theorem start_iff (s : ℕ) : IsStart s ↔ b s = 0 ∧ b (s-1) ≠ 0 := by
  unfold IsStart
  by_cases hs : s=1 <;> simp [hs, b]

private theorem odd_start (x : ℕ) : IsStart (2*x+1) ↔ b x = 1 := by
  by_cases hx : x=0
  · simp [hx, start_iff, b]
  rw [start_iff, bo _ (by omega), show 2*x+1-1=2*x by omega, be]
  omega

/-- At a start, the preceding value is 2 for an odd index and 1 for an even index. -/
private theorem pred_start (s : ℕ) (hs : IsStart s) :
    b (s-1) = if s%2=0 then 1 else 2 := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have hsmall : 2 ≤ s := by
      by_contra! h
      interval_cases s <;> simp [start_iff, b] at hs
    split
    next he =>
      have hprev : s-1 = 2*(s/2-1)+1 := by omega
      have hp : 0 < s/2-1 := by
        by_contra! h
        have : s = 2 := by omega
        norm_num [this, start_iff, be, b] at hs
      rw [start_iff, hprev, bo _ hp] at hs
      have hz : b (s/2) = 0 := by
        have h := hs.1
        nth_rw 1 [show s=2*(s/2) by omega, be] at h
        omega
      have h := ih (s/2) (by omega) ((start_iff _).mpr ⟨hz, by omega⟩)
      rw [hprev, bo _ hp]
      split at h <;> omega
    next he =>
      have hs' : IsStart (2*(s/2)+1) := by
        rwa [show 2*(s/2)+1=s by omega]
      rw [show s-1=2*(s/2) by omega, be, (odd_start _).mp hs']

private def digit : DyckStep → ℕ
  | U => 0
  | D => 1

/-- Encode up and down steps as the binary digits following the leading 1. -/
private def code (w : List DyckStep) : ℕ :=
  w.foldl (fun x s => 2*x + digit s) 1

private theorem code_append (w : List DyckStep) (s : DyckStep) :
    code (w ++ [s]) = 2*code w + digit s := by simp [code]

private theorem code_range (w : List DyckStep) :
    2^w.length ≤ code w ∧ code w < 2^(w.length+1) := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w s ih =>
    rw [code_append, List.length_append, List.length_singleton, pow_succ, pow_succ' (n := w.length+1)]
    cases s <;> simp [digit] <;> omega

private theorem code_bij (d x : ℕ) (hx : 2^d ≤ x ∧ x < 2^(d+1)) :
    ∃! w : List DyckStep, w.length = d ∧ code w = x := by
  induction d generalizing x with
  | zero =>
    have : x = 1 := by norm_num at hx; omega
    subst x
    exact ⟨[], ⟨rfl,rfl⟩, fun w hw => List.length_eq_zero_iff.mp hw.1⟩
  | succ d ih =>
    have hy : 2^d ≤ x/2 ∧ x/2 < 2^(d+1) := by
      rw [pow_succ 2 d, pow_succ 2 (d+1)] at hx
      omega
    obtain ⟨w, ⟨hw,hc⟩, hu⟩ := ih (x/2) hy
    let s := if x%2=0 then U else D
    have hs : digit s = x%2 := by dsimp [s]; split <;> simp [digit] <;> omega
    refine ⟨w++[s], ⟨by simp [hw], by rw [code_append,hc,hs]; omega⟩, ?_⟩
    intro v hv
    induction v using List.reverseRecOn with
    | nil => simp at hv
    | append_singleton v t _ =>
      obtain ⟨hl, hv⟩ := hv
      rw [List.length_append, List.length_singleton] at hl
      rw [code_append] at hv
      have ht : digit t < 2 := by cases t <;> decide
      have he : code v = x/2 := by omega
      rw [hu v ⟨by omega, he⟩]
      congr 1
      have : digit t = digit s := by omega
      apply congrArg (fun a => [a])
      exact (show Function.Injective digit from by intro a b h; cases a <;> cases b <;> first | rfl | contradiction) this

private def Valid (w : List DyckStep) : Prop :=
  ∀ i, (w.take i).count D ≤ (w.take i).count U

private theorem valid_append (w : List DyckStep) (s : DyckStep) :
    Valid (w++[s]) ↔ Valid w ∧ (w++[s]).count D ≤ (w++[s]).count U := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have hi := h (min i w.length)
      rw [List.take_append_of_le_length (Nat.min_le_right ..)] at hi
      rwa [← List.take_take, List.take_of_length_le (le_refl _)] at hi
    · have hh := h (w++[s]).length
      rwa [List.take_of_length_le (le_refl _)] at hh
  · rintro ⟨h, hf⟩ i
    by_cases hi : i ≤ w.length
    · simpa [List.take_append_of_le_length hi] using h i
    · rwa [List.take_of_length_le (by simpa using (show w.length+1 ≤ i by omega))]

/-- A valid prefix has a positive value whose exponent is its height. A down step at
height zero kills the value, and all subsequent steps preserve zero. -/
private theorem code_value (w : List DyckStep) :
    (Valid w → b (code w) = 2^(w.count U - w.count D)) ∧
    (¬ Valid w → b (code w) = 0) := by
  classical
  induction w using List.reverseRecOn with
  | nil => simp [code, b, Valid]
  | append_singleton w s ih =>
    have hp : 0 < code w := lt_of_lt_of_le (by positivity) (code_range w).1
    rw [valid_append, code_append]
    cases s
    · simp only [digit, add_zero, be, List.count_append,
        show [U].count U = 1 by decide, show [U].count D = 0 by decide]
      constructor
      · rintro ⟨hv, _⟩
        have hh := hv w.length
        simp at hh
        rw [ih.1 hv, show w.count U + 1 - w.count D = (w.count U - w.count D)+1 by omega,
          pow_succ']
      · intro hn
        rw [ih.2 (fun hv => hn ⟨hv, by simpa using Nat.le_succ_of_le (hv w.length |>.trans_eq (by simp))⟩)]
    · simp only [digit, bo _ hp, List.count_append,
        show [D].count U = 0 by decide, show [D].count D = 1 by decide, Nat.add_zero]
      constructor
      · rintro ⟨hv, hh⟩
        rw [ih.1 hv, show w.count U - w.count D = (w.count U - (w.count D+1))+1 by omega,
          pow_succ]
        omega
      · intro hn
        by_cases hv : Valid w
        · have hh := hv w.length
          simp at hh
          have hlt : ¬ w.count D + 1 ≤ w.count U := fun h => hn ⟨hv, h⟩
          have he : w.count U = w.count D := by omega
          simp [ih.1 hv, he]
        · simp [ih.2 hv]

private theorem code_one (w : List DyckStep) :
    b (code w) = 1 ↔ Valid w ∧ w.count U = w.count D := by
  classical
  by_cases hv : Valid w
  · have hh := hv w.length
    simp at hh
    rw [code_value w |>.1 hv]
    constructor
    · intro h
      have hz : w.count U - w.count D = 0 := by
        by_contra! hn
        obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn
        rw [hk, pow_succ] at h
        omega
      exact ⟨hv, by omega⟩
    · rintro ⟨_, he⟩
      simp [he]
  · simp [hv, (code_value w).2 hv]

/-- The greatest positive index at each binary depth follows the alternating path. -/
private def lastPos : ℕ → ℕ
  | 0 => 1
  | d+1 => 2*lastPos d + d%2

private theorem last_spec (d : ℕ) :
    (2^d ≤ lastPos d ∧ lastPos d < 2^(d+1)) ∧
    b (lastPos d) = (if d%2=0 then 1 else 2) ∧
    (∀ x, 2^d ≤ x → x < 2^(d+1) → b x ≠ 0 → x ≤ lastPos d) := by
  induction d with
  | zero => norm_num [lastPos, b]; omega
  | succ d ih =>
    obtain ⟨⟨hl, hu⟩, hb, hm⟩ := ih
    refine ⟨?_, ?_, ?_⟩
    · simp only [lastPos, pow_succ' (n := d), pow_succ' (n := d+1)]
      omega
    · rw [lastPos]
      by_cases he : d%2=0
      · have hn : (d+1)%2≠0 := by omega
        simp [he, hn, be] at *
        omega
      · have hn : (d+1)%2=0 := by omega
        have hr : d%2=1 := by omega
        have hp : 0 < lastPos d := lt_of_lt_of_le (by positivity) hl
        simp [hn, hr, bo _ hp] at *
        omega
    · intro x hx hy hn
      rw [pow_succ' (n := d)] at hx
      rw [pow_succ' (n := d+1)] at hy
      have hp : 0 < x/2 := by
        have : 0 < 2^d := by positivity
        omega
      have hparent : b (x/2) ≠ 0 := by
        intro hz
        by_cases hr : x%2=0
        · exact hn (calc b x = b (2*(x/2)) := congrArg b (by omega)
                         _ = 0 := by simp [be, hz])
        · exact hn (calc b x = b (2*(x/2)+1) := congrArg b (by omega)
                         _ = 0 := by simp [bo _ hp, hz])
      have hmax := hm (x/2) (by omega) (by omega) hparent
      rw [lastPos]
      by_contra! h
      have hr : x=2*(x/2)+1 := by omega
      have he : d%2=0 := by omega
      have hq : x/2=lastPos d := by omega
      rw [hr, bo _ hp, hq, hb, if_pos he] at hn
      exact hn rfl

private theorem last_length (d : ℕ) : lastPos d + 1 + L d = 2^(d+1) := by
  have hmod : ∀ d : ℕ, 2^(d+1)%3 = 2-d%2 := by
    intro d
    induction d with
    | zero => decide
    | succ d ih =>
      rw [pow_succ' (n := d+1), Nat.mul_mod, ih]
      have : d%2=0 ∨ d%2=1 := by omega
      rcases this with h | h
      · have hd : (d+1)%2=1 := by omega
        simp [h, hd]
      · have hd : (d+1)%2=0 := by omega
        simp [h, hd]
  induction d with
  | zero => decide
  | succ d ih =>
    have h := hmod d
    simp only [L, lastPos, pow_succ' (n := d+1)] at *
    omega

private theorem even_start (x : ℕ) :
    IsStart (2*x) ↔ IsStart x ∧ x%2=1 := by
  by_cases h : x < 2
  · interval_cases x <;> simp [start_iff, b]
  have hp : 0 < x-1 := by omega
  have heq : 2*x-1=2*(x-1)+1 := by omega
  constructor
  · intro hs
    rw [start_iff, be, heq, bo _ hp] at hs
    have ht : IsStart x := (start_iff _).mpr ⟨by omega, by omega⟩
    have hb := pred_start x ht
    exact ⟨ht, by split at hb <;> omega⟩
  · rintro ⟨hs, hx⟩
    have hb := pred_start x hs
    rw [if_neg (by omega)] at hb
    rw [start_iff, be, heq, bo _ hp, hb]
    have hz := ((start_iff x).mp hs).1
    simp [hz]

private theorem unit_level (m x : ℕ) (hx : 2^m ≤ x ∧ x < 2^(m+1))
    (hb : b x = 1) : m%2=0 := by
  obtain ⟨w, ⟨hw, hc⟩, _⟩ := code_bij m x hx
  have hv := (code_one w).mp (hc ▸ hb)
  let p : DyckWord := ⟨w, hv.2, hv.1⟩
  have hh := p.two_mul_semilength_eq_length
  change 2*p.semilength = w.length at hh
  omega

private theorem unit_count (j : ℕ) :
    ((Finset.Ico (2^(2*j)) (2^(2*j+1))).filter (fun x => b x=1)).card = catalan j := by
  classical
  let S := (Finset.Ico (2^(2*j)) (2^(2*j+1))).filter (fun x => b x=1)
  let f (p : {p : DyckWord // p.semilength = j}) : S :=
    ⟨code p.1.toList, by
      have hl := p.1.two_mul_semilength_eq_length
      rw [p.2] at hl
      exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr (hl ▸ code_range p.1.toList),
        (code_one _).mpr ⟨p.1.count_D_le_count_U, p.1.count_U_eq_count_D⟩⟩⟩
  have hf : Function.Bijective f := by
    constructor
    · intro p q h
      have he : code p.1.toList = code q.1.toList := congrArg Subtype.val h
      have hl := p.1.two_mul_semilength_eq_length
      rw [p.2] at hl
      have hk := q.1.two_mul_semilength_eq_length
      rw [q.2] at hk
      obtain ⟨w, _, hu⟩ := code_bij (2*j) (code p.1.toList) (hl ▸ code_range p.1.toList)
      apply Subtype.ext
      exact DyckWord.ext ((hu _ ⟨hl.symm,rfl⟩).trans (hu _ ⟨hk.symm,he.symm⟩).symm)
    · intro x
      have hx := Finset.mem_filter.mp x.2
      obtain ⟨w, ⟨hw,hc⟩, _⟩ := code_bij (2*j) x (Finset.mem_Ico.mp hx.1)
      have hv := (code_one w).mp (hc ▸ hx.2)
      let p : DyckWord := ⟨w,hv.2,hv.1⟩
      have hl := p.two_mul_semilength_eq_length
      change 2*p.semilength = w.length at hl
      exact ⟨⟨p,by omega⟩, Subtype.ext hc⟩
  rw [← DyckWord.card_dyckWord_semilength_eq_catalan, Fintype.card_congr (Equiv.ofBijective f hf)]
  exact (Fintype.card_coe S).symm

private def Starts (d : ℕ) : Finset ℕ :=
  (Finset.Ico (2^d) (2^(d+1))).filter (fun s => b s=0 ∧ (s=1 ∨ b (s-1)≠0))

private theorem mem_Starts (d s : ℕ) :
    s ∈ Starts d ↔ (2^d ≤ s ∧ s < 2^(d+1)) ∧ IsStart s := by
  simp [Starts, IsStart]

/-- At depth d+1, a start comes from a balanced word of depth d if d is even,
or from a balanced word of depth d-1 followed by a down step and an up step. -/
private theorem starts_succ (d : ℕ) : (Starts (d+1)).card = catalan (d/2) := by
  classical
  let j := d/2
  let T := (Finset.Ico (2^(2*j)) (2^(2*j+1))).filter (fun x => b x=1)
  rw [← unit_count j]
  change (Starts (d+1)).card = T.card
  symm
  have hd : d = 2*j + d%2 := by dsimp [j]; omega
  have bounds (m s r : ℕ) (hr : r<2) :
      (2^(m+1) ≤ 2*s+r ∧ 2*s+r < 2^(m+1+1)) ↔
      (2^m ≤ s ∧ s < 2^(m+1)) := by
    rw [pow_succ' (n := m), pow_succ' (n := m+1)]
    omega
  by_cases hpar : d%2=0
  · have hdepth : d=2*j := by omega
    refine Finset.card_bij (fun x _ => 2*x+1) ?_ (by intros; omega) ?_
    · intro x hx
      obtain ⟨hx,hb⟩ := Finset.mem_filter.mp hx
      exact (mem_Starts ..).mpr ⟨(bounds d x 1 (by decide)).mpr
        (hdepth ▸ Finset.mem_Ico.mp hx), (odd_start _).mpr hb⟩
    · intro s hs
      obtain ⟨hr,hst⟩ := (mem_Starts ..).mp hs
      by_cases h : s%2=0
      · rw [show s=2*(s/2) by omega] at hst hr
        obtain ⟨ht,he⟩ := (even_start _).mp hst
        have hodd : s/2 = 2*(s/4)+1 := by omega
        rw [hodd] at ht
        have hb := (odd_start _).mp ht
        have hr' := (bounds d (s/2) 0 (by decide)).mp (by simpa using hr)
        have hdpos : 0<d := by
          by_contra! hz
          have hd0 : d=0 := by omega
          norm_num [hd0] at hr'
          have hfour : s/4=0 := by omega
          simp [hfour, b] at hb
        have hr'' : 2^(d-1) ≤ s/4 ∧ s/4 < 2^(d-1+1) :=
          (bounds (d-1) (s/4) 1 (by decide)).mp (by rw [show d-1+1=d by omega, ← hodd]; exact hr')
        have := unit_level _ _ hr'' hb
        omega
      · have he : s=2*(s/2)+1 := by omega
        refine ⟨s/2, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ?_, (odd_start _).mp (he ▸ hst)⟩, he.symm⟩
        rw [← hdepth]
        exact (bounds d _ 1 (by decide)).mp (he ▸ hr)
  · have hdepth : d=2*j+1 := by omega
    refine Finset.card_bij (fun x _ => 2*(2*x+1)) ?_ (by intros; omega) ?_
    · intro x hx
      obtain ⟨hx,hb⟩ := Finset.mem_filter.mp hx
      refine (mem_Starts ..).mpr ⟨?_, (even_start _).mpr ⟨(odd_start _).mpr hb, by omega⟩⟩
      have hbound := (bounds d (2*x+1) 0 (by decide)).mpr
      simp only [Nat.add_zero] at hbound
      apply hbound
      rw [hdepth]
      exact (bounds (2*j) x 1 (by decide)).mpr (Finset.mem_Ico.mp hx)
    · intro s hs
      obtain ⟨hr,hst⟩ := (mem_Starts ..).mp hs
      have he : s%2=0 := by
        by_contra hn
        have he : s=2*(s/2)+1 := by omega
        have hx := (bounds d (s/2) 1 (by decide)).mp (he ▸ hr)
        exact hpar (unit_level _ _ hx ((odd_start _).mp (he ▸ hst)))
      have hh : s=2*(s/2) := by omega
      obtain ⟨ht,ho⟩ := (even_start _).mp (hh ▸ hst)
      have ho' : s/2=2*(s/4)+1 := by omega
      refine ⟨s/4, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ?_, (odd_start _).mp (ho' ▸ ht)⟩, by omega⟩
      have hx := (bounds d (s/2) 0 (by decide)).mp (by simpa [← hh] using hr)
      rw [hdepth, ho'] at hx
      exact (bounds (2*j) (s/4) 1 (by decide)).mp hx

private theorem mem_below (m s : ℕ) : s ∈ startsBelow m ↔ s < m ∧ IsStart s := by
  simp [startsBelow, IsStart]

private theorem count_below (d : ℕ) :
    (startsBelow (2^(d+1))).card = ∑ j ∈ Finset.range d, catalan (j/2) := by
  classical
  induction d with
  | zero =>
    have h : startsBelow 2 = ∅ := by
      ext x
      simp only [mem_below, Finset.notMem_empty, iff_false]
      rintro ⟨hx, hs⟩
      interval_cases x <;> simp [start_iff, b] at hs
    simp [h]
  | succ d ih =>
    have hu : startsBelow (2^(d+1+1)) = startsBelow (2^(d+1)) ∪ Starts (d+1) := by
      ext x
      simp only [Finset.mem_union, mem_below, mem_Starts]
      have hh : 2^(d+1) ≤ 2^(d+1+1) := by rw [pow_succ]; omega
      constructor
      · rintro ⟨hx,hs⟩
        by_cases h : x < 2^(d+1)
        · exact Or.inl ⟨h,hs⟩
        · exact Or.inr ⟨⟨by omega,hx⟩,hs⟩
      · rintro (⟨hx,hs⟩ | ⟨⟨_,hx⟩,hs⟩) <;> exact ⟨by omega,hs⟩
    have hd : Disjoint (startsBelow (2^(d+1))) (Starts (d+1)) := by
      rw [Finset.disjoint_left]
      intro x hx hy
      have := (mem_below ..).mp hx
      have := (mem_Starts ..).mp hy
      omega
    rw [hu, Finset.card_union_of_disjoint hd, ih, starts_succ, Finset.sum_range_succ]

private theorem pow_positive_value (d : ℕ) : b (2^d) ≠ 0 := by
  induction d with
  | zero => simp [b]
  | succ d ih => simp [pow_succ' (n := d), be, ih]

/-- The last positive index and the next power of two bound the final run at depth n. -/
private theorem block_witness (n : ℕ) (hn : 1 ≤ n) : IsBlockLen (c (n-1)) (L n) := by
  classical
  let s := lastPos n + 1
  have hend : s + L n = 2^(n+1) := last_length n
  have hpos : 0 < L n := by
    have hh : 2^2 ≤ (2:ℕ)^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
    unfold L
    omega
  obtain ⟨⟨hlo,_⟩, hb, hmax⟩ := last_spec n
  have hzero (x : ℕ) (hxs : s ≤ x) (hx : x < 2^(n+1)) : b x = 0 := by
    by_contra h
    have hh := hmax x (by dsimp [s] at hxs; omega) hx h
    dsimp [s] at hxs
    omega
  have hs : IsStart s := by
    refine (start_iff _).mpr ⟨hzero s le_rfl (by omega), ?_⟩
    simp only [s, Nat.add_sub_cancel, hb]
    split <;> decide
  have heq : startsBelow (2^(n+1)) = insert s (startsBelow s) := by
    ext x
    simp only [Finset.mem_insert, mem_below]
    constructor
    · rintro ⟨hx, hst⟩
      rcases lt_trichotomy x s with h | h | h
      · exact Or.inr ⟨h,hst⟩
      · exact Or.inl h
      · exact False.elim (((start_iff _).mp hst).2
          (hzero (x-1) (by omega) (by omega)))
    · rintro (rfl | ⟨hx,hst⟩)
      · exact ⟨by omega, hs⟩
      · exact ⟨by omega,hst⟩
  have hcard := count_below n
  rw [heq, Finset.card_insert_of_notMem (fun h => (Nat.lt_irrefl s) ((mem_below ..).mp h).1)] at hcard
  refine ⟨s, hs, ?_, fun i hi => hzero _ (by omega) (by omega), ?_⟩
  · simpa only [c, show n-1+1=n by omega] using hcard
  · rw [hend]
    exact pow_positive_value _

private theorem unique_block {k l r : ℕ} (hl : IsBlockLen k l) (hr : IsBlockLen k r) :
    l = r := by
  obtain ⟨s, hs, hsc, hsz, hse⟩ := hl
  obtain ⟨t, ht, htc, htz, hte⟩ := hr
  have hlt {x y : ℕ} (hx : IsStart x) (hxy : x < y) :
      (startsBelow x).card < (startsBelow y).card := by
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
    · intro z hz
      obtain ⟨hh,hz'⟩ := (mem_below ..).mp hz
      exact (mem_below ..).mpr ⟨by omega,hz'⟩
    · intro he
      have hmem := (mem_below y x).mpr ⟨hxy,hx⟩
      rw [← he] at hmem
      exact (Nat.lt_irrefl x) ((mem_below ..).mp hmem).1
  have heq : s=t := by
    rcases lt_trichotomy s t with h | h | h
    · have := hlt hs h
      omega
    · exact h
    · have := hlt ht h
      omega
  subst t
  rcases lt_trichotomy l r with h | h | h
  · exact (hse (htz l h)).elim
  · exact h
  · exact (hte (hsz r h)).elim

end OMA.A264784Proof

open OMA.S_oeis_a264784 OMA.A264784Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a264784.main := by
  classical
  intro n hn
  have h := block_witness n hn
  unfold a
  rw [dif_pos ⟨_,h⟩]
  exact unique_block (Nat.find_spec _) h
