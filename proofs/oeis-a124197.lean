import OMAStatements.S_oeis_a124197

-- Problem: A124197 second differences count odd divisors: good sets with both ends are odd-difference progressions
-- Upstream: formal-conjectures :0 (declaration OMA.S_oeis_a124197.main)
-- Credit: @weizj99 (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace A124197

open OMA.S_oeis_a124197

def fam (lo hi : ℕ) : Finset (Finset ℕ) :=
  (Finset.Icc lo hi).powerset.filter Good

theorem mem_fam {lo hi : ℕ} {s : Finset ℕ} :
    s ∈ fam lo hi ↔ s ⊆ Finset.Icc lo hi ∧ Good s := by
  simp [fam]

def ends (n : ℕ) : Finset (Finset ℕ) :=
  ((fam 1 (n+2)).filter (fun s => 1 ∈ s)).filter (fun s => n+2 ∈ s)

def moveUp (s : Finset ℕ) : Finset ℕ := s.image Nat.succ

theorem mem_moveUp (s : Finset ℕ) (x : ℕ) : x.succ ∈ moveUp s ↔ x ∈ s := by
  simp [moveUp]

theorem moveUp_inj : Function.Injective moveUp := by
  intro s t h
  ext x
  rw [← mem_moveUp s x, h, mem_moveUp]

theorem moveUp_good (s : Finset ℕ) : Good (moveUp s) ↔ Good s := by
  constructor
  · intro h x hx y hy hxy ⟨k, hk⟩
    have hm := h x.succ ((mem_moveUp s x).mpr hx) y.succ ((mem_moveUp s y).mpr hy)
      (by omega) ⟨k+1, by omega⟩
    apply (mem_moveUp s ((x+y)/2)).mp
    convert hm using 1
    omega
  · intro h x hx y hy hxy ⟨k, hk⟩
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hy
    have hm := h i hi j hj (by omega) ⟨k-1, by omega⟩
    exact Finset.mem_image.mpr ⟨(i+j)/2, hm, by omega⟩

theorem moveUp_fam {s : Finset ℕ} {lo hi : ℕ} :
    moveUp s ∈ fam (lo+1) (hi+1) ↔ s ∈ fam lo hi := by
  rw [mem_fam, mem_fam, moveUp_good]
  apply and_congr_left
  intro _
  constructor
  · intro h x hx
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp (h ((mem_moveUp s x).mpr hx))
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  · intro h x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp (h hy)
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩

theorem shiftCard (lo hi : ℕ) : (fam (lo+1) (hi+1)).card = (fam lo hi).card := by
  have he : fam (lo+1) (hi+1) = (fam lo hi).image moveUp := by
    ext s
    constructor
    · intro hs
      have hpos {x : ℕ} (hx : x ∈ s) : 0 < x := by
        have := (Finset.mem_Icc.mp ((mem_fam.mp hs).1 hx)).1
        omega
      have hsub : moveUp (s.image Nat.pred) = s := by
        ext x
        constructor
        · intro hx
          obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
          have hp := hpos hz
          have heq : z.pred.succ = z := Nat.succ_pred_eq_of_pos hp
          simpa only [heq] using hz
        · intro hx
          have hp := hpos hx
          exact Finset.mem_image.mpr ⟨x.pred, Finset.mem_image_of_mem _ hx, Nat.succ_pred_eq_of_pos hp⟩
      exact Finset.mem_image.mpr ⟨_, moveUp_fam.mp (hsub.symm ▸ hs), hsub⟩
    · intro hs
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hs
      exact moveUp_fam.mpr ht
  rw [he, Finset.card_image_of_injective _ moveUp_inj]

theorem withoutLeft (lo hi : ℕ) :
    (fam lo hi).filter (fun s => lo ∉ s) = fam (lo+1) hi := by
  ext s
  simp only [Finset.mem_filter, mem_fam]
  constructor
  · rintro ⟨⟨hs,hg⟩, hn⟩
    refine ⟨?_,hg⟩
    intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp (hs hx)
    have hne : x ≠ lo := by rintro rfl; exact hn hx
    exact Finset.mem_Icc.mpr ⟨by omega,hb⟩
  · rintro ⟨hs,hg⟩
    refine ⟨⟨?_,hg⟩,?_⟩
    · intro x hx
      obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp (hs hx)
      exact Finset.mem_Icc.mpr ⟨by omega,hb⟩
    · intro hx
      have := (Finset.mem_Icc.mp (hs hx)).1
      omega

theorem withoutRight (lo hi : ℕ) :
    (fam lo (hi+1)).filter (fun s => hi+1 ∉ s) = fam lo hi := by
  ext s
  simp only [Finset.mem_filter, mem_fam]
  constructor
  · rintro ⟨⟨hs,hg⟩, hn⟩
    refine ⟨?_,hg⟩
    intro x hx
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp (hs hx)
    have hne : x ≠ hi+1 := by rintro rfl; exact hn hx
    exact Finset.mem_Icc.mpr ⟨ha,by omega⟩
  · rintro ⟨hs,hg⟩
    refine ⟨⟨?_,hg⟩,?_⟩
    · intro x hx
      obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp (hs hx)
      exact Finset.mem_Icc.mpr ⟨ha,by omega⟩
    · intro hx
      have := (Finset.mem_Icc.mp (hs hx)).2
      omega

theorem secondDiff (n : ℕ) :
    (a (n+2) : ℤ) - 2*a (n+1) + a n = (ends n).card := by
  have splitAt (u : Finset (Finset ℕ)) (k : ℕ) :
      (u.filter (fun s => k ∈ s)).card + (u.filter (fun s => k ∉ s)).card = u.card := by
    exact Finset.card_filter_add_card_filter_not fun s => k ∈ s
  have h₁ := splitAt (fam 1 (n+2)) 1
  have h₂ := splitAt (fam 1 (n+1)) 1
  rw [withoutLeft, shiftCard 1 (n+1)] at h₁
  rw [withoutLeft, shiftCard 1 n] at h₂
  have h₃ := splitAt ((fam 1 (n+2)).filter (fun s => 1 ∈ s)) (n+2)
  have he : (((fam 1 (n+2)).filter (fun s => 1 ∈ s)).filter (fun s => n+2 ∉ s))
      = (fam 1 (n+1)).filter (fun s => 1 ∈ s) := by
    ext s
    have h : (s ∈ fam 1 (n+2) ∧ n+2 ∉ s) ↔ s ∈ fam 1 (n+1) := by
      simpa only [Finset.mem_filter] using (Finset.ext_iff.mp (withoutRight 1 (n+1)) s)
    simp only [Finset.mem_filter]
    tauto
  rw [he] at h₃
  change (ends n).card + _ = _ at h₃
  change ((fam 1 (n+2)).card : ℤ) - 2*(fam 1 (n+1)).card + (fam 1 n).card = _
  omega

def Adj (S : Finset ℕ) (a b : ℕ) : Prop :=
  a ∈ S ∧ b ∈ S ∧ a < b ∧ ∀ z ∈ S, a < z → z < b → False

lemma next_exists {S : Finset ℕ} {a N : ℕ} (ha : a ∈ S) (hN : N ∈ S) (hlt : a < N) :
    ∃ b ≤ N, Adj S a b := by
  classical
  let T := S.filter fun x => a < x
  have hm : N ∈ T := Finset.mem_filter.mpr ⟨hN, hlt⟩
  have hne : T.Nonempty := ⟨N, hm⟩
  let b := T.min' hne
  obtain ⟨hb, hab⟩ := Finset.mem_filter.mp (T.min'_mem hne)
  refine ⟨b, T.min'_le _ hm, ha, hb, hab, ?_⟩
  intro z hz haz hzb
  have hle : b ≤ z := T.min'_le _ (Finset.mem_filter.mpr ⟨hz, haz⟩)
  omega

lemma adj_odd {S : Finset ℕ} (h : Good S) {a b : ℕ} (hab : Adj S a b) :
    Odd (b-a) := by
  obtain ⟨ha,hb,hlt,hgap⟩ := hab
  rw [Nat.odd_iff]
  by_contra hn
  have he : Even (a+b) := by rw [Nat.even_iff]; omega
  exact hgap _ (h a ha b hb hlt he) (by omega) (by omega)

lemma adj_dist {S : Finset ℕ} (h : Good S) {a b c : ℕ}
    (hab : Adj S a b) (hbc : Adj S b c) : c-b = b-a := by
  have h₁ := (Nat.odd_iff.mp (adj_odd h hab))
  have h₂ := (Nat.odd_iff.mp (adj_odd h hbc))
  obtain ⟨ha,_,hab,hn₁⟩ := hab
  obtain ⟨_,hc,hbc,hn₂⟩ := hbc
  have he : Even (a+c) := by rw [Nat.even_iff]; omega
  have hm := h a ha c hc (by omega) he
  have hl : ¬ (a+c)/2 < b := fun hh => hn₁ _ hm (by omega) hh
  have hr : ¬ b < (a+c)/2 := fun hh => hn₂ _ hm hh (by omega)
  omega

lemma suffix {S : Finset ℕ} (h : Good S) {N : ℕ} (hN : N ∈ S) (a b : ℕ)
    (hab : Adj S a b) (hbN : b ≤ N) (x : ℕ) (hax : a ≤ x) (hxN : x ≤ N) :
    x ∈ S ↔ b-a ∣ x-a := by
  have hab' := hab.2.2.1
  by_cases he : x = a
  · subst x
    simp [hab.1]
  by_cases hl : x < b
  · constructor
    · intro hx
      exact (hab.2.2.2 x hx (by omega) hl).elim
    · intro hh
      have := Nat.le_of_dvd (by omega : 0 < x-a) hh
      omega
  by_cases heb : x = b
  · subst x
    simp [hab.2.1]
  obtain ⟨c,hc,hbc⟩ := next_exists hab.2.1 hN (by omega : b < N)
  have hi := suffix h hN b c hbc hc x (by omega) hxN
  rw [adj_dist h hab hbc] at hi
  rw [hi, show x-a = (x-b)+(b-a) by omega]
  constructor
  · intro hd
    exact dvd_add hd (dvd_refl _)
  · intro hd
    have hh := Nat.dvd_sub hd (dvd_refl (b-a))
    simpa using hh
termination_by N-a
decreasing_by omega

def prog (n d : ℕ) : Finset ℕ := (Finset.Icc 1 (n+2)).filter fun x => d ∣ x-1

lemma mem_prog {n d x : ℕ} : x ∈ prog n d ↔ (1 ≤ x ∧ x ≤ n+2) ∧ d ∣ x-1 := by
  simp [prog]

lemma identify {n : ℕ} {S : Finset ℕ} (hs : S ⊆ Finset.Icc 1 (n+2)) (hg : Good S)
    (h₁ : 1 ∈ S) (h₂ : n+2 ∈ S) :
    ∃ d ∈ (n+1).divisors.filter Odd, S = prog n d := by
  obtain ⟨b,hb,hadj⟩ := next_exists h₁ h₂ (by omega : 1 < n+2)
  have hd := (suffix hg h₂ 1 b hadj hb (n+2) (by omega) (by omega)).mp h₂
  have hd' : b-1 ∣ n+1 := by simpa using hd
  refine ⟨b-1, Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hd', by omega⟩, adj_odd hg hadj⟩, ?_⟩
  ext x
  rw [mem_prog]
  constructor
  · intro hx
    have hi := Finset.mem_Icc.mp (hs hx)
    exact ⟨hi, (suffix hg h₂ 1 b hadj hb x hi.1 hi.2).mp hx⟩
  · rintro ⟨hi,hdx⟩
    exact (suffix hg h₂ 1 b hadj hb x hi.1 hi.2).mpr hdx

lemma prog_good (n d : ℕ) (hd : Odd d) : Good (prog n d) := by
  intro x hx y hy hxy he
  obtain ⟨⟨hx₁,hx₂⟩,i,hi⟩ := mem_prog.mp hx
  obtain ⟨⟨hy₁,hy₂⟩,j,hj⟩ := mem_prog.mp hy
  have hsum : x+y = 2+d*(i+j) := by rw [Nat.mul_add]; omega
  have hij : Even (i+j) := by
    by_contra hn
    have ho := hd.mul (Nat.not_even_iff_odd.mp hn)
    rw [Nat.odd_iff] at ho
    rw [Nat.even_iff] at he
    omega
  obtain ⟨k,hk⟩ := hij
  have hmid : (x+y)/2 = 1+d*k := by
    rw [hk,Nat.mul_add] at hsum
    omega
  exact mem_prog.mpr ⟨⟨by omega, by omega⟩, ⟨k, by omega⟩⟩

lemma prog_step {n d e : ℕ} (hd : d ∣ n+1) (he : e ∣ n+1)
    (h : prog n d = prog n e) : d = e := by
  have aux (k : ℕ) (hk : k ∣ n+1) : 1+k ∈ prog n k := by
    have := Nat.le_of_dvd (by omega : 0 < n+1) hk
    exact mem_prog.mpr ⟨⟨by omega, by omega⟩, by simp⟩
  have h₁ := (mem_prog.mp (h ▸ aux d hd : 1+d ∈ prog n e)).2
  have h₂ := (mem_prog.mp (h.symm ▸ aux e he : 1+e ∈ prog n d)).2
  exact Nat.dvd_antisymm (by simpa using h₂) (by simpa using h₁)

lemma endpoints_image (n : ℕ) :
    ends n = ((n+1).divisors.filter Odd).image (prog n) := by
  classical
  ext S
  simp only [ends, fam, Finset.mem_filter, Finset.mem_powerset, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨hs,hg⟩,h₁⟩,h₂⟩
    obtain ⟨d,hd,he⟩ := identify hs hg h₁ h₂
    exact ⟨d, Finset.mem_filter.mp hd, he.symm⟩
  · rintro ⟨d,⟨hd,ho⟩,rfl⟩
    have hd' := (Nat.mem_divisors.mp hd).1
    exact ⟨⟨⟨fun x hx => Finset.mem_Icc.mpr (mem_prog.mp hx).1, prog_good n d ho⟩,
      mem_prog.mpr ⟨⟨by omega, by omega⟩, by simp⟩⟩,
      mem_prog.mpr ⟨⟨by omega, by omega⟩, by simpa using hd'⟩⟩

lemma ends_card (n : ℕ) : (ends n).card = a001227 (n+1) := by
  classical
  rw [endpoints_image]
  apply Finset.card_image_of_injOn
  intro d hd e he heq
  exact prog_step (Nat.mem_divisors.mp (Finset.mem_filter.mp hd).1).1
    (Nat.mem_divisors.mp (Finset.mem_filter.mp he).1).1 heq

end A124197

theorem OMA.solution : type_of% @OMA.S_oeis_a124197.main := by
  intro n
  rw [A124197.secondDiff, A124197.ends_card]
