import PairedRectangleProfile

namespace TriLower.TwoUnmatched
open Fig8 TriLower.LatticeTable TriLower.SquareProfile

def reflect (q : Tile) : Tile := ⟨q.b,q.a,q.d⟩

def Axes.rotate : Axes → Axes | .xy => .xw | .xw => .yw | .yw => .xy
def Axes.reflect : Axes → Axes | .xy => .xy | .xw => .yw | .yw => .xw

theorem rotate_partner (D : ℕ) (g : Axes) (q : Tile) :
    rotate D (partner g q) = partner g.rotate (rotate D q) := by
  cases g <;> simp [rotate,partner,Axes.rotate] <;> omega

theorem reflect_partner (g : Axes) (q : Tile) :
    reflect (partner g q) = partner g.reflect (reflect q) := by
  cases g <;> rfl

variable {D n : ℕ} {T : Fin n → Tile} {a b : Fin n} {ι : Type*}

theorem rotate_certificate (C : CertifiedTable D T) : CertifiedTable D (rotate D ∘ T) := by
  refine ⟨C.nonzero,C.unique,?_,?_,?_⟩
  · intro i
    have h := C.bounded i
    by_cases s : 0≤(T i).d
    · simp only [Bounded,Function.comp_apply,rotate,min_eq_left s,max_eq_right s,add_zero] at h ⊢
      omega
    · have z := le_of_not_ge s
      simp only [Bounded,Function.comp_apply,rotate,min_eq_right z,max_eq_left z,add_zero] at h ⊢
      omega
  · intro i j ij
    have h := C.separated i j ij
    by_cases p : 0≤(T i).d <;> by_cases q : 0≤(T j).d
    all_goals first | have pp := le_of_not_ge p | skip
    all_goals first | have qq := le_of_not_ge q | skip
    all_goals simp_all only [Separated,Function.comp_apply,rotate,min_eq_left,max_eq_right,
      min_eq_right,max_eq_left,add_zero]
    all_goals omega
  · intro x y xx yy xy
    obtain ⟨i,hi⟩ := C.cover (D-x-y) x (by linarith) xx (by linarith)
    have h := (inside_rotate D (T i) (D-x-y) x).mpr hi
    rw [show (D:ℝ)-(D-x-y)-x = y by ring] at h
    exact ⟨i,h⟩

theorem reflect_certificate (C : CertifiedTable D T) : CertifiedTable D (reflect ∘ T) := by
  refine ⟨C.nonzero,C.unique,?_,?_,?_⟩
  · intro i
    have h := C.bounded i
    simp only [Bounded,Function.comp_apply,reflect] at h ⊢
    omega
  · intro i j ij
    have h := C.separated i j ij
    simp only [Separated,Function.comp_apply,reflect] at h ⊢
    omega
  · intro x y xx yy xy
    obtain ⟨i,hi⟩ := C.cover y x yy xx (by linarith)
    refine ⟨i,?_⟩
    have turn (q : Tile) : inside q y x → inside (reflect q) x y := by
      rcases q with ⟨l,f,d⟩
      by_cases z : 0≤d <;> simp [inside,reflect,z,add_comm,and_comm,and_left_comm,and_assoc]
    exact turn _ hi

def FullPairing.rotated (P : FullPairing T a b ι) (D : ℕ) :
    FullPairing (rotate D ∘ T) a b ι where
  up := P.up
  down := P.down
  axes j := (P.axes j).rotate
  positive := P.positive
  paired j := (congrArg (rotate D) (P.paired j)).trans (rotate_partner ..)
  injective := P.injective
  unmatched := P.unmatched
  exhaustive := P.exhaustive

def FullPairing.reflected (P : FullPairing T a b ι) :
    FullPairing (reflect ∘ T) a b ι where
  up := P.up
  down := P.down
  axes j := (P.axes j).reflect
  positive := P.positive
  paired j := (congrArg reflect (P.paired j)).trans (reflect_partner ..)
  injective := P.injective
  unmatched := P.unmatched
  exhaustive := P.exhaustive

def FullPairing.exchange (P : FullPairing T a b ι) : FullPairing T b a ι where
  up := P.up
  down := P.down
  axes := P.axes
  positive := P.positive
  paired := P.paired
  injective := P.injective
  unmatched j := (P.unmatched j).symm
  exhaustive i := by
    rcases P.exhaustive i with h|h|h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)

private theorem profile_normal [Fintype ι] (P : FullPairing T a b ι) (C : CertifiedTable D T)
    (nf : Normalized D (T a) (T b)) (pa : 0<(T a).d) (pb : 0<(T b).d) :
    ∃ H W S, Profile S H W ∧ S.card≤Fintype.card ι ∧ ∀ e∈S, width e≠H := by
  by_cases x : 0<(T b).a
  · exact ⟨_,_,P.left_profile C nf pa pb x⟩
  obtain ⟨aa,ab,ba,bb,split,total⟩ := nf
  have fresh : Normalized D ((reflect ∘ T) a) ((reflect ∘ T) b) :=
    ⟨ab,aa,bb,ba,by change (T b).b+(T b).a=(T a).d; omega,total⟩
  exact ⟨_,_,P.reflected.left_profile (reflect_certificate C) fresh pa pb
    (show 0<(T b).b by omega)⟩

/-- Two unpaired upright triangles of complementary sizes force a positive perfect
squared rectangle, encoded by its horizontal level graph. Its number of squares
is at most the number of matched pairs, and every square side differs from the height. -/
theorem FullPairing.rectangle [Fintype ι] (P : FullPairing T a b ι)
    (C : CertifiedTable D T) (ne : a≠b) (pa : 0<(T a).d) (pb : 0<(T b).d)
    (total : (T a).d+(T b).d=D) :
    ∃ H W S, Profile S H W ∧ S.card≤Fintype.card ι ∧ ∀ e∈S, width e≠H := by
  obtain ⟨j,hj,h⟩ := normalize (C.bounded a) (C.bounded b) pa pb (C.separated a b ne) total
  interval_cases j
  · rcases h with h|h
    · exact profile_normal P C h pa pb
    · exact profile_normal P.exchange C h pb pa
  · rcases h with h|h
    · exact profile_normal (P.rotated D) (rotate_certificate C) h pa pb
    · exact profile_normal (P.exchange.rotated D) (rotate_certificate C) h pb pa
  · rcases h with h|h
    · exact profile_normal ((P.rotated D).rotated D) (rotate_certificate (rotate_certificate C)) h pa pb
    · exact profile_normal ((P.exchange.rotated D).rotated D) (rotate_certificate (rotate_certificate C)) h pb pa

end TriLower.TwoUnmatched
