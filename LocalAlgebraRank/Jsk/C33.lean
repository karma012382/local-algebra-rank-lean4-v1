/-!
# `LocalAlgebraRank.Jsk.C33`

Part of the LocalAlgebraRank package.
-/

set_option genInjectivity false
set_option genCtorIdx false

namespace LocalAlgebraRank.Jsk.C33

def m2 (x : Nat) : Nat := Nat.mod x 2
def b0 (x : Nat) : Nat := Nat.mod x 2
def b1 (x : Nat) : Nat := Nat.mod (Nat.div x 2) 2
def b2 (x : Nat) : Nat := Nat.mod (Nat.div x 4) 2
def b3 (x : Nat) : Nat := Nat.mod (Nat.div x 8) 2
def b4 (x : Nat) : Nat := Nat.mod (Nat.div x 16) 2
def b5 (x : Nat) : Nat := Nat.mod (Nat.div x 32) 2

def mk (c0 c1 c2 c3 c4 c5 : Nat) : Nat :=
  Nat.add c0 (Nat.add (Nat.mul 2 c1) (Nat.add (Nat.mul 4 c2) (Nat.add (Nat.mul 8 c3)
    (Nat.add (Nat.mul 16 c4) (Nat.mul 32 c5)))))

def xr (x y : Nat) : Nat :=
  mk (m2 (Nat.add (b0 x) (b0 y))) (m2 (Nat.add (b1 x) (b1 y))) (m2 (Nat.add (b2 x) (b2 y)))
    (m2 (Nat.add (b3 x) (b3 y))) (m2 (Nat.add (b4 x) (b4 y))) (m2 (Nat.add (b5 x) (b5 y)))

def mulN (x y : Nat) : Nat :=
  mk (Nat.mul (b0 x) (b0 y))
     (m2 (Nat.add (Nat.mul (b0 x) (b1 y)) (Nat.mul (b1 x) (b0 y))))
     (m2 (Nat.add (Nat.add (Nat.mul (b0 x) (b2 y)) (Nat.mul (b1 x) (b1 y))) (Nat.mul (b2 x) (b0 y))))
     (m2 (Nat.add (Nat.mul (b0 x) (b3 y)) (Nat.mul (b3 x) (b0 y))))
     (m2 (Nat.add (Nat.add (Nat.mul (b0 x) (b4 y)) (Nat.mul (b1 x) (b3 y)))
       (Nat.add (Nat.mul (b3 x) (b1 y)) (Nat.mul (b4 x) (b0 y)))))
     (m2 (Nat.add (Nat.add (Nat.add (Nat.mul (b0 x) (b5 y)) (Nat.mul (b1 x) (b4 y))) (Nat.mul (b2 x) (b3 y)))
       (Nat.add (Nat.add (Nat.mul (b3 x) (b2 y)) (Nat.mul (b4 x) (b1 y))) (Nat.mul (b5 x) (b0 y)))))

def par (f x : Nat) : Nat :=
  m2 (Nat.add (Nat.add (Nat.add (Nat.mul (b0 f) (b0 x)) (Nat.mul (b1 f) (b1 x)))
    (Nat.add (Nat.mul (b2 f) (b2 x)) (Nat.mul (b3 f) (b3 x))))
    (Nat.add (Nat.mul (b4 f) (b4 x)) (Nat.mul (b5 f) (b5 x))))

def sp2 (w x y : Nat) : Bool :=
  Nat.beq w 0 || (Nat.beq w x || (Nat.beq w y || Nat.beq w (xr x y)))

def compat (u z v zz : Nat) : Bool := sp2 (mulN u v) z zz

def okF (f : Nat) : Bool := Nat.blt 0 f && Nat.blt f 64

abbrev G := Nat × List Nat

noncomputable def memN (l : List Nat) (z : Nat) : Bool :=
  List.rec false (fun x _ ih => Nat.beq x z || ih) l

noncomputable def memG (L : List G) (u z : Nat) : Bool :=
  List.rec false (fun g _ ih => (Nat.beq g.1 u && memN g.2 z) || ih) L

noncomputable def remN (z : Nat) (l : List Nat) : List Nat :=
  List.rec [] (fun x _ ih => cond (Nat.beq x z) ih (x :: ih)) l

noncomputable def remG (u z : Nat) (L : List G) : List G :=
  List.rec [] (fun g _ ih => cond (Nat.beq g.1 u) ((g.1, remN z g.2) :: ih) (g :: ih)) L

noncomputable def filtN (p : Nat → Bool) (l : List Nat) : List Nat :=
  List.rec [] (fun x _ ih => cond (p x) (x :: ih) ih) l

noncomputable def filtC (u z : Nat) (R : List G) : List G :=
  List.rec [] (fun g _ ih => (g.1, filtN (fun zz => compat u z g.1 zz) g.2) :: ih) R

def rng : Nat → List Nat
  | 0 => []
  | n+1 => n :: rng n

noncomputable def genG (p : Nat → Nat → Bool) (us : List Nat) : List G :=
  List.rec [] (fun u _ ih => (u, filtN (p u) (rng 64)) :: ih) us

noncomputable def initL (b : Nat) : List G := genG (fun u z => compat u z 1 b) (rng 64)

noncomputable def initR (a : Nat) : List G := genG (fun v zz => compat 1 a v zz) (rng 64)

noncomputable def noneR (u z v : Nat) (zs : List Nat) : Bool :=
  List.rec true (fun zz _ ih => !(compat u z v zz) && ih) zs
noncomputable def noneL (v zz u : Nat) (zs : List Nat) : Bool :=
  List.rec true (fun z _ ih => !(compat u z v zz) && ih) zs

noncomputable def killL (R : List G) (u z f : Nat) : Bool :=
  List.rec true (fun g _ ih => (Nat.beq (par f g.1) 0 || noneR u z g.1 g.2) && ih) R
noncomputable def killR (L : List G) (v zz f : Nat) : Bool :=
  List.rec true (fun g _ ih => (Nat.beq (par f g.1) 0 || noneL v zz g.1 g.2) && ih) L

noncomputable def isNil (l : List Nat) : Bool := List.rec true (fun _ _ _ => false) l

noncomputable def perpG (L : List G) (f : Nat) : Bool :=
  List.rec true (fun g _ ih => (Nat.beq (par f g.1) 0 || isNil g.2) && ih) L

inductive Step where
  | kl (u z f : Nat)
  | kr (v zz f : Nat)

inductive Tm where
  | tl (f : Nat)
  | tr (f : Nat)

structure Run where
  ss : List Step
  t : Tm

inductive Tail where
  | fin (t : Tm)
  | split (ψ : Nat) (rs : List Run)

structure PCert where
  pre : List Step
  tail : Tail

noncomputable def stepOK (s : Step) (L R : List G) : Option (List G × List G) :=
  Step.casesOn (motive := fun _ => Option (List G × List G)) s
    (fun u z f => cond (okF f && killL R u z f) (some (remG u z L, R)) none)
    (fun v zz f => cond (okF f && killR L v zz f) (some (L, remG v zz R)) none)

noncomputable def exec (ss : List Step) : List G → List G → Option (List G × List G) :=
  List.rec (fun L R => some (L, R))
    (fun s _ ih => fun L R => Option.casesOn (motive := fun _ => Option (List G × List G)) (stepOK s L R)
      none (fun p => ih p.1 p.2)) ss

noncomputable def tmOK (t : Tm) (L R : List G) : Bool :=
  Tm.casesOn (motive := fun _ => Bool) t (fun f => okF f && perpG L f) (fun f => okF f && perpG R f)

noncomputable def runOK (r : Run) (L R : List G) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (exec r.ss L R) false (fun p => tmOK r.t p.1 p.2)

noncomputable def brZ (L R : List G) (u : Nat) (zs : List Nat) : List Run → Option (List Run) :=
  List.rec (fun rs => some rs)
    (fun z _ ih => fun rs => List.casesOn (motive := fun _ => Option (List Run)) rs none
      (fun r rs' => cond (runOK r L (filtC u z R)) (ih rs') none)) zs

noncomputable def brG (L R : List G) (ψ : Nat) (gs : List G) : List Run → Option (List Run) :=
  List.rec (fun rs => some rs)
    (fun g _ ih => fun rs => cond (Nat.beq (par ψ g.1) 0) (ih rs)
      (Option.casesOn (motive := fun _ => Option (List Run)) (brZ L R g.1 g.2 rs) none ih)) gs

noncomputable def tailOK (t : Tail) (L R : List G) : Bool :=
  Tail.casesOn (motive := fun _ => Bool) t (fun tm => tmOK tm L R)
    (fun ψ rs => okF ψ && Option.casesOn (motive := fun _ => Bool) (brG L R ψ L rs) false
      (fun rs' => isNilR rs'))
where isNilR (l : List Run) : Bool := List.casesOn (motive := fun _ => Bool) l true (fun _ _ => false)

noncomputable def chkPair (a b : Nat) (c : PCert) : Bool :=
  Option.casesOn (motive := fun _ => Bool) (exec c.pre (initL b) (initR a)) false
    (fun p => tailOK c.tail p.1 p.2)

noncomputable def allCerts (l : List (Nat × Nat × PCert)) : Bool :=
  List.rec true (fun x _ ih => chkPair x.1 x.2.1 x.2.2 && ih) l

theorem allCerts_nil : allCerts [] = true := rfl

theorem allCerts_cons {a b : Nat} {c : PCert} {l : List (Nat × Nat × PCert)} (h1 : chkPair a b c = true)
    (h2 : allCerts l = true) : allCerts ((a, b, c) :: l) = true := by
  show (chkPair a b c && allCerts l) = true
  rw [h1, h2]; rfl

end LocalAlgebraRank.Jsk.C33
