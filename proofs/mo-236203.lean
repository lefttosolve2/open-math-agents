import OMAStatements.S_mo_236203

namespace D8Pos
open OMA.S_mo_236203

def cnt (f : ℕ → ℕ) (n a : ℕ) : ℕ := ((Finset.Icc 1 n).filter (fun i => f i=a)).card
lemma cnt_zero (f : ℕ → ℕ) (a : ℕ) : cnt f 0 a=0 := by simp [cnt]
lemma cnt_succ (f : ℕ → ℕ) (n a : ℕ) :
    cnt f (n+1) a=cnt f n a+if f (n+1)=a then 1 else 0 := by
  have hI : Finset.Icc 1 (n+1)=insert (n+1) (Finset.Icc 1 n) := by
    ext i;simp only [Finset.mem_Icc,Finset.mem_insert];omega
  by_cases he : f (n+1)=a <;> simp [cnt,hI,Finset.filter_insert,he]
lemma pos_eq (f : ℕ → ℕ) (n : ℕ) : Pos f n=cnt f n (f n) := rfl
lemma pos_pos (f : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ Pos f n := by
  apply Finset.card_pos.mpr
  exact ⟨n,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn,le_rfl⟩,rfl⟩⟩
lemma rank_lt (f : ℕ → ℕ) {i j : ℕ} (hi : 1 ≤ i) (hij : i<j) (hf : f i=f j) :
    Pos f i<Pos f j := by
  apply Finset.card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro x hx
    obtain ⟨hx,hxf⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨(Finset.mem_Icc.mp hx).1,(Finset.mem_Icc.mp hx).2.trans hij.le⟩,hxf.trans hf⟩
  · intro he
    have hj : j ∈ (Finset.Icc 1 j).filter (fun x => f x=f j) := by simp;omega
    rw [← he] at hj
    have := (Finset.mem_Icc.mp (Finset.mem_filter.mp hj).1).2
    omega
lemma rank_inj (f : ℕ → ℕ) {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (hf : f i=f j) (hr : Pos f i=Pos f j) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · have := rank_lt f hi h hf;omega
  · exact h
  · have := rank_lt f hj h hf.symm;omega
lemma rank_hit (f : ℕ → ℕ) (n a r : ℕ) (hr : 1 ≤ r) (hn : r ≤ cnt f n a) :
    ∃ j,1 ≤ j ∧ j ≤ n ∧ f j=a ∧ Pos f j=r := by
  have H : ∃ k,r ≤ cnt f k a := ⟨n,hn⟩
  let k := Nat.find H
  have hk : r ≤ cnt f k a := Nat.find_spec H
  have hkn : k ≤ n := Nat.find_min' H hn
  have hk0 : k ≠ 0 := by intro h;rw [h,cnt_zero] at hk;omega
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hk0
  have hlt : cnt f t a<r := by
    have hh : ¬r ≤ cnt f t a := Nat.find_min H (by change t<k;omega)
    omega
  have hs := cnt_succ f t a
  by_cases he : f (t+1)=a
  · refine ⟨t+1,by omega,by omega,he,?_⟩
    rw [pos_eq,he]
    simp only [if_pos he] at hs
    rw [ht] at hk
    simp only [Nat.succ_eq_add_one] at hk
    omega
  · simp only [if_neg he,add_zero] at hs
    rw [ht] at hk
    simp only [Nat.succ_eq_add_one] at hk
    rw [hs] at hk
    omega
lemma lattice (f : ℕ → ℕ) (n r : ℕ) (hr : 1 ≤ r) :
    cnt (Pos f) n (r+1) ≤ cnt (Pos f) n r := by
  let S := (Finset.Icc 1 n).filter (fun i => Pos f i=r+1)
  let T := (Finset.Icc 1 n).filter (fun i => Pos f i=r)
  have hh (i : S) : ∃ j,1 ≤ j ∧ j ≤ i.val ∧ f j=f i.val ∧ Pos f j=r :=
    rank_hit f i.val (f i.val) r hr (by
      have hi := (Finset.mem_filter.mp i.property).2
      rw [← pos_eq,hi];omega)
  choose J hJ using hh
  let F : S → T := fun i => ⟨J i,Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨(hJ i).1,(hJ i).2.1.trans
      (Finset.mem_Icc.mp (Finset.mem_filter.mp i.property).1).2⟩,(hJ i).2.2.2⟩⟩
  change S.card ≤ T.card
  apply Finset.card_le_card_of_injective (f := F)
  intro i j he
  apply Subtype.ext
  have heJ : J i=J j := congrArg Subtype.val he
  apply rank_inj f
    (Finset.mem_Icc.mp (Finset.mem_filter.mp i.property).1).1
    (Finset.mem_Icc.mp (Finset.mem_filter.mp j.property).1).1
  · calc f i.val=f (J i) := (hJ i).2.2.1.symm
         _=f (J j) := congrArg f heJ
         _=f j.val := (hJ j).2.2.1
  · exact (Finset.mem_filter.mp i.property).2.trans (Finset.mem_filter.mp j.property).2.symm
end D8Pos

namespace D8Pos
open OMA.S_mo_236203
lemma corner (g : ℕ → ℕ) (n : ℕ) (hR : 1 ≤ g (n+1))
    (hl : ∀ r,1 ≤ r → cnt g (n+1) (r+1) ≤ cnt g (n+1) r)
    (hd : ∀ r s,1 ≤ r → 1 ≤ s → (s ≤ cnt g n r ↔ r ≤ cnt (Pos g) n s)) :
    cnt (Pos g) n (Pos g (n+1))+1=g (n+1) := by
  let R := g (n+1)
  let S := Pos g (n+1)
  have hS : 1 ≤ S := pos_pos g (by omega)
  have hc : S=cnt g n R+1 := by
    have hh := cnt_succ g n R
    simp only [show g (n+1)=R from rfl,if_pos rfl] at hh
    exact hh
  have hup : cnt (Pos g) n S<R := by
    have hh := hd R S hR hS
    omega
  have hlo : R-1 ≤ cnt (Pos g) n S := by
    by_cases he : R=1
    · omega
    · have hr : 1 ≤ R-1 := by omega
      have hh := hl (R-1) hr
      have hrr : R-1+1=R := by omega
      have hn : g (n+1) ≠ R-1 := by change R ≠ R-1;omega
      have hs := cnt_succ g n (R-1)
      simp only [if_neg hn,add_zero] at hs
      rw [hrr,hs] at hh
      apply (hd (R-1) S hr hS).mp
      change cnt g (n+1) R ≤ cnt g n (R-1) at hh
      exact hh
  change cnt (Pos g) n S+1=R
  omega
lemma duality (g : ℕ → ℕ) (hp : ∀ n,1 ≤ n → 1 ≤ g n)
    (hl : ∀ n r,1 ≤ r → cnt g n (r+1) ≤ cnt g n r) :
    ∀ n r s,1 ≤ r → 1 ≤ s → (s ≤ cnt g n r ↔ r ≤ cnt (Pos g) n s) := by
  intro n
  induction n with
  | zero =>
      intro r s hr hs
      simp only [cnt_zero]
      omega
  | succ n ih =>
      have hcorner := corner g n (hp (n+1) (by omega)) (hl (n+1)) ih
      intro r s hr hs
      change s ≤ cnt g (n+1) r ↔ r ≤ cnt (Pos g) (n+1) s
      have hh := ih r s hr hs
      have hc := cnt_succ g n r
      have hd := cnt_succ (Pos g) n s
      have hself := cnt_succ g n (g (n+1))
      have hpos : Pos g (n+1)=cnt g n (g (n+1))+1 := by
        simpa [pos_eq] using hself
      by_cases hrR : r=g (n+1)
      · subst r
        by_cases hsS : s=Pos g (n+1)
        · subst s
          simp only [eq_self_iff_true,ite_true,add_zero] at hc hd
          omega
        · have hne : Pos g (n+1) ≠ s := Ne.symm hsS
          simp only [eq_self_iff_true,ite_true,if_neg hne,add_zero] at hc hd
          omega
      · have hneR : g (n+1) ≠ r := Ne.symm hrR
        by_cases hsS : s=Pos g (n+1)
        · subst s
          simp only [if_neg hneR,eq_self_iff_true,ite_true,add_zero] at hc hd
          omega
        · have hneS : Pos g (n+1) ≠ s := Ne.symm hsS
          simp only [if_neg hneR,if_neg hneS,add_zero] at hc hd
          omega

lemma involution_lattice (g : ℕ → ℕ) (hp : ∀ n,1 ≤ n → 1 ≤ g n)
    (hl : ∀ n r,1 ≤ r → cnt g n (r+1) ≤ cnt g n r) :
    ∀ n,1 ≤ n → Pos (Pos g) n=g n := by
  intro n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hh := corner g m (hp (m+1) (by omega)) (hl (m+1)) (duality g hp hl m)
  have hc := cnt_succ (Pos g) m (Pos g (m+1))
  simp at hc
  rw [pos_eq]
  exact hc.trans hh
lemma whole : ∀ f : ℕ → ℕ,∀ n : ℕ,1 ≤ n → Pos (Pos (Pos f)) n=Pos f n := by
  intro f
  exact involution_lattice (Pos f) (fun n hn => pos_pos f hn) (lattice f)
end D8Pos

theorem OMA.solution : type_of% @OMA.S_mo_236203.main := D8Pos.whole
