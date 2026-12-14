From mathcomp Require Import ssrbool eqtype fintype fingroup perm.
From Stdlib Require Import List ZArith Znumtheory.
From Collatz Require Import Constants.
Import ListNotations.
Open Scope Z_scope.

(* MathComp's alternating group on five points, as a subtype of S_5.
   The kernel of odd_perm consists exactly of the even permutations. *)
Definition state := 'I_5.
Definition A5 := { g : 'S_5 | odd_perm g = false }.
Definition zero : state := @Ordinal 5 0 (eq_refl true).
Definition one  : state := @Ordinal 5 1 (eq_refl true).
Definition two  : state := @Ordinal 5 2 (eq_refl true).
Definition three : state := @Ordinal 5 3 (eq_refl true).
Definition four : state := @Ordinal 5 4 (eq_refl true).
Definition states := [zero; one; two; three; four].
Definition index (i : state) : nat := val i.
Definition key (p : state -> state) := map (fun i => index (p i)) states.

(* Applying the head first gives g_m o ... o g_1. *)
Fixpoint G (gs : list A5) (i : state) : state :=
  match gs with
  | [] => i
  | g :: rest => G rest (proj1_sig g i)
  end.

Definition d (i : state) : Z := nth (index i) [0; 1; 3; 7; 10] 0.
Definition T (x : Z) := if x mod 2 =? 0 then x / 2 else (3*x+1) / 2.
Definition iterate (n : nat) (x : Z) := Nat.iter n T x.
Definition L (gs : list A5) := (59 * length gs + 6)%nat.

Definition same_key (u v : list nat) : bool :=
  if list_eq_dec Nat.eq_dec u v then true else false.
Fixpoint lookup (k : list nat) (rows : list (list nat * (Z * Z))) : Z * Z :=
  match rows with
  | [] => (0,0)  (* unreachable on A5 *)
  | (u,rw) :: more => if same_key k u then rw else lookup k more
  end.

(* The first Bezout coefficient, reduced as in pow(a,-1,m). *)
Definition inverse (a m : Z) := fst (fst (extgcd a m)) mod m.

(* Recursing on the tail first packs the blocks backwards. *)
Fixpoint pack_blocks (gs : list A5) : Z * Z :=
  match gs with
  | [] => (0,2)
  | g :: rest =>
      let '(a,m) := pack_blocks rest in
      let '(r,w) := lookup (key (proj1_sig g)) constants in
      let h := ((a-w) * inverse (3^34) m) mod m in
      (r + 2^59 * h, m * 2^59)
  end.

Definition prefixes := [(4,1); (8,2); (24,4); (34,5); (49,7); (48,8)].
Definition candidate (a m : Z) (row : Z * Z) :=
  let '(b,c) := row in
  let q := ((a-c) * inverse 9 m) mod m in
  64*q + b.
Definition has_bits (l : nat) (x : Z) : Prop :=
  2^(Z.of_nat l - 1) <= x < 2^Z.of_nat l.
Definition fits (l : nat) (x : Z) : bool :=
  (2^(Z.of_nat l - 1) <=? x) && (x <? 2^Z.of_nat l).

Definition pack_seed (gs : list A5) : Z :=
  let '(a,m) := pack_blocks gs in
  (* find returns the first successful candidate. The proof rules out None. *)
  match find (fits (L gs)) (map (candidate a m) prefixes) with
  | Some x => x
  | None => 0
  end.

(* The theorem is stated here as a closed proposition. Proofs.v supplies
   a proof term, without declaring any axiom or parameter. *)
Definition pack_seed_statement : Prop :=
  forall gs : list A5,
    let m := length gs in
    let L := (59 * m + 6)%nat in
    let x := pack_seed gs in
    let y := iterate L x in
    let G_zero := G gs zero in
    (* The seed has exactly L bits. *)
    has_bits L x
    (* After L steps we get an even anchor v plus the offset of state G_zero. *)
    /\ (exists v : Z, 0 <= v /\ v mod 2 = 0 /\ y = v + d G_zero)
    (* So when G_zero is state 0 or 1, the parity of y is G_zero. *)
    /\ (G_zero = zero \/ G_zero = one -> y mod 2 = Z.of_nat (index G_zero)).
