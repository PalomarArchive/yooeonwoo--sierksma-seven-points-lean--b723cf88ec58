module

public import SierksmaSevenPoints.SignRules

@[expose] public section

namespace SierksmaSevenPoints.Cases

theorem pa021 {s : Bool} {a b c : Point} (h : Sgn s (area a b c)) :
    Sgn (!s) (area a c b) := by
  have he : area a c b = -(area a b c) := by unfold area; ring
  rw [he]
  exact sign_negate h

theorem pa102 {s : Bool} {a b c : Point} (h : Sgn s (area a b c)) :
    Sgn (!s) (area b a c) := by
  have he : area b a c = -(area a b c) := by unfold area; ring
  rw [he]
  exact sign_negate h

theorem pa120 {s : Bool} {a b c : Point} (h : Sgn s (area a b c)) :
    Sgn s (area b c a) := by
  have he : area b c a = (area a b c) := by unfold area; ring
  rw [he]
  exact h

theorem pa201 {s : Bool} {a b c : Point} (h : Sgn s (area a b c)) :
    Sgn s (area c a b) := by
  have he : area c a b = (area a b c) := by unfold area; ring
  rw [he]
  exact h

theorem pa210 {s : Bool} {a b c : Point} (h : Sgn s (area a b c)) :
    Sgn (!s) (area c b a) := by
  have he : area c b a = -(area a b c) := by unfold area; ring
  rw [he]
  exact sign_negate h

theorem pd012354 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket a b c d f e) := by
  have he : bracket a b c d f e = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd013245 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket a b d c e f) := by
  have he : bracket a b d c e f = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd013254 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket a b d c f e) := by
  have he : bracket a b d c f e = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd102345 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket b a c d e f) := by
  have he : bracket b a c d e f = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd102354 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket b a c d f e) := by
  have he : bracket b a c d f e = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd103245 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket b a d c e f) := by
  have he : bracket b a d c e f = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd103254 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket b a d c f e) := by
  have he : bracket b a d c f e = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd014523 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket a b e f c d) := by
  have he : bracket a b e f c d = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd014532 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket a b e f d c) := by
  have he : bracket a b e f d c = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd015423 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket a b f e c d) := by
  have he : bracket a b f e c d = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd015432 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket a b f e d c) := by
  have he : bracket a b f e d c = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd104523 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket b a e f c d) := by
  have he : bracket b a e f c d = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd104532 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket b a e f d c) := by
  have he : bracket b a e f d c = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd105423 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket b a f e c d) := by
  have he : bracket b a f e c d = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd105432 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket b a f e d c) := by
  have he : bracket b a f e d c = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd230145 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket c d a b e f) := by
  have he : bracket c d a b e f = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd230154 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket c d a b f e) := by
  have he : bracket c d a b f e = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd231045 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket c d b a e f) := by
  have he : bracket c d b a e f = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd231054 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket c d b a f e) := by
  have he : bracket c d b a f e = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd320145 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket d c a b e f) := by
  have he : bracket d c a b e f = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd320154 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket d c a b f e) := by
  have he : bracket d c a b f e = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd321045 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket d c b a e f) := by
  have he : bracket d c b a e f = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd321054 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket d c b a f e) := by
  have he : bracket d c b a f e = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd234501 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket c d e f a b) := by
  have he : bracket c d e f a b = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd234510 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket c d e f b a) := by
  have he : bracket c d e f b a = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd235401 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket c d f e a b) := by
  have he : bracket c d f e a b = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd235410 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket c d f e b a) := by
  have he : bracket c d f e b a = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd324501 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket d c e f a b) := by
  have he : bracket d c e f a b = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd324510 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket d c e f b a) := by
  have he : bracket d c e f b a = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd325401 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket d c f e a b) := by
  have he : bracket d c f e a b = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd325410 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket d c f e b a) := by
  have he : bracket d c f e b a = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd450123 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket e f a b c d) := by
  have he : bracket e f a b c d = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd450132 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket e f a b d c) := by
  have he : bracket e f a b d c = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd451023 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket e f b a c d) := by
  have he : bracket e f b a c d = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd451032 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket e f b a d c) := by
  have he : bracket e f b a d c = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd540123 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket f e a b c d) := by
  have he : bracket f e a b c d = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd540132 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket f e a b d c) := by
  have he : bracket f e a b d c = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd541023 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket f e b a c d) := by
  have he : bracket f e b a c d = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd541032 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket f e b a d c) := by
  have he : bracket f e b a d c = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd452301 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket e f c d a b) := by
  have he : bracket e f c d a b = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd452310 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket e f c d b a) := by
  have he : bracket e f c d b a = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd453201 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket e f d c a b) := by
  have he : bracket e f d c a b = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd453210 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket e f d c b a) := by
  have he : bracket e f d c b a = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd542301 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket f e c d a b) := by
  have he : bracket f e c d a b = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

theorem pd542310 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket f e c d b a) := by
  have he : bracket f e c d b a = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd543201 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn (!s) (bracket f e d c a b) := by
  have he : bracket f e d c a b = -(bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact sign_negate h

theorem pd543210 {s : Bool} {a b c d e f : Point} (h : Sgn s (bracket a b c d e f)) :
    Sgn s (bracket f e d c b a) := by
  have he : bracket f e d c b a = (bracket a b c d e f) := by unfold bracket area; ring
  rw [he]
  exact h

def fixture : Fin 7 → Point := ![![0,0], ![2,13], ![7,3], ![13,29], ![19,11], ![31,17], ![37,41]]

theorem bracket_ne {x : Fin 7 → Point} (hg : Generic x) (a b c d e f : Fin 7)
    (h : bracket (fixture a) (fixture b) (fixture c) (fixture d) (fixture e) (fixture f) ≠ 0) :
    bracket (x a) (x b) (x c) (x d) (x e) (x f) ≠ 0 :=
  hg 2 ![a,b,c,d,e,f,a] ⟨fixture, h⟩

end SierksmaSevenPoints.Cases
