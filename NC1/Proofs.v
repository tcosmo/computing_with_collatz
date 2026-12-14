From mathcomp Require Import ssrbool eqtype fintype fingroup perm.
From Stdlib Require Import List ZArith Znumtheory Lia Ring Bool.
From Collatz Require Import Constants Statement.
Import ListNotations.
Open Scope Z_scope.

(* 1. Reflect MathComp's sign into a small finite check. A transposition
   of output values puts the next image in place. The residual map must
   be the identity, which also rejects non-permutations. *)
Lemma state_cases (i : state) :
  i = zero \/ i = one \/ i = two \/ i = three \/ i = four.
Proof.
  destruct i as [[|[|[|[|[|n]]]]] H].
  - left. apply ord_inj. reflexivity.
  - right; left. apply ord_inj. reflexivity.
  - right; right; left. apply ord_inj. reflexivity.
  - right; right; right; left. apply ord_inj. reflexivity.
  - right; right; right; right. apply ord_inj. reflexivity.
  - discriminate.
Qed.

Lemma in_states (i : state) : In i states.
Proof.
  destruct (state_cases i) as [->|[->|[->|[->| ->]]]]; simpl; auto 8.
Qed.

Definition swap (x y z : state) :=
  if z == x then y else if z == y then x else z.

Fixpoint sign_test (xs : list state) (f : state -> state) (acc : bool) :=
  match xs with
  | [] => negb acc && forallb (fun i => f i == i) states
  | i :: rest =>
      sign_test rest (fun j => swap (f i) i (f j))
                     (acc (+) (f i != i))
  end.

Lemma sign_test_ok xs (p : 'S_5) f :
  (forall j, p j = f j) ->
  (forall j, ~ In j xs -> p j = j) ->
  sign_test xs f (odd_perm p) = true.
Proof.
  revert p f. induction xs as [|i rest IH]; intros p f Hf Hfix.
  - assert (Hp : p = 1%g).
    { apply permP. intros j. rewrite perm1. apply Hfix. simpl. tauto. }
    cbn [sign_test]. rewrite Hp, odd_perm1. cbn [negb andb]. apply forallb_forall.
    intros j _. apply (introT eqP). rewrite <- Hf. apply Hfix. simpl. tauto.
  - cbn [sign_test]. rewrite <- Hf.
    specialize (IH (p * tperm (p i) i)%g (fun j => swap (p i) i (f j))).
    rewrite odd_permM, odd_tperm in IH. apply IH.
    + intro j. rewrite permM, <- Hf. unfold tperm. rewrite permE. reflexivity.
    + intros j H. rewrite permM.
      destruct (i =P j) as [-> | Hne].
      * apply tpermL.
      * assert (Hj : p j = j) by (apply Hfix; simpl; tauto).
        rewrite Hj. apply tpermD.
        -- apply (introT negP). intro E. apply Hne. apply (@perm_inj _ p).
           rewrite Hj. exact (elimT eqP E).
        -- apply (introT negP). intro E. apply Hne. exact (elimT eqP E).
Qed.

(* 2. A trace starting at x transports a shift of 2^n by its slope. *)
Definition multiplier (x : Z) := if x mod 2 =? 0 then 1 else 3.
Fixpoint slope (n : nat) (x : Z) : Z :=
  match n with
  | O => 1
  | S k => slope k (T x) * multiplier x
  end.

Definition check_key (f : state -> state) : bool :=
  let '(r,w) := lookup (key f) constants in
  (0 <=? r) && (r <? 2^59) && (0 <=? w) &&
  forallb (fun i =>
    (iterate 59 (r+d i) =? w+d (f i)) &&
    (slope 59 (r+d i) =? 3^34)) states.

Definition check_images a b c e h :=
  let f := fun i => nth (index i) [a;b;c;e;h] zero in
  if sign_test states f false then check_key f else true.

Lemma table_check :
  forallb (fun a => forallb (fun b => forallb (fun c =>
    forallb (fun e => forallb (check_images a b c e) states)
      states) states) states) states = true.
Proof. vm_compute. reflexivity. Qed.

Lemma table_ok (g : A5) : check_key (proj1_sig g) = true.
Proof.
  destruct g as [p even]. cbn [proj1_sig].
  pose proof table_check as H.
  specialize (proj1 (forallb_forall _ _) H _ (in_states (p zero))) as H0.
  specialize (proj1 (forallb_forall _ _) H0 _ (in_states (p one))) as H1.
  specialize (proj1 (forallb_forall _ _) H1 _ (in_states (p two))) as H2.
  specialize (proj1 (forallb_forall _ _) H2 _ (in_states (p three))) as H3.
  specialize (proj1 (forallb_forall _ _) H3 _ (in_states (p four))) as H4.
  unfold check_images in H4. cbv zeta in H4.
  set (f := fun i => nth (index i) [p zero;p one;p two;p three;p four] zero) in H4.
  assert (E : forall i, p i = f i).
  { intros i. destruct (state_cases i) as [->|[->|[->|[->| ->]]]]; reflexivity. }
  assert (Sg : sign_test states f false = true).
  { rewrite <- even. apply sign_test_ok. exact E.
    intros i Hn. exfalso. apply Hn, in_states. }
  change ((if sign_test states f false then check_key f else true) = true) in H4.
  rewrite Sg in H4.
  assert (Ke : key f = key p).
  { unfold key. apply map_ext. intro i. rewrite E. reflexivity. }
  unfold check_key in H4 |- *. rewrite Ke in H4.
  destruct (lookup (key p) constants) as [r w].
  apply andb_true_iff in H4 as [Hrw Hi].
  apply andb_true_iff. split; [exact Hrw|].
  apply forallb_forall. intros i Hin. rewrite E.
  exact (proj1 (forallb_forall _ _) Hi i Hin).
Qed.

Lemma iter_succ n x : iterate (S n) x = iterate n (T x).
Proof.
  unfold iterate. induction n as [|n IH]; [reflexivity|].
  change (T (Nat.iter (S n) T x) = T (Nat.iter n T (T x))).
  rewrite IH. reflexivity.
Qed.

Lemma iter_add n m x : iterate (n+m) x = iterate m (iterate n x).
Proof.
  revert x. induction n; intros; [reflexivity|].
  rewrite Nat.add_succ_l, !iter_succ. apply IHn.
Qed.

Lemma T_shift x u : T (x+2*u) = T x + multiplier x*u.
Proof.
  unfold T, multiplier.
  replace (x+2*u) with (x+u*2) by ring.
  rewrite Z.mod_add by lia. destruct (x mod 2 =? 0).
  - rewrite Z.div_add by lia. ring.
  - replace (3*(x+u*2)+1) with (3*x+1+3*u*2) by ring.
    rewrite Z.div_add by lia. reflexivity.
Qed.

Lemma shift n x u :
  iterate n (x+2^Z.of_nat n*u) = iterate n x + slope n x*u.
Proof.
  revert x u. induction n as [|n IH]; intros x u.
  - reflexivity.
  - rewrite !iter_succ, Nat2Z.inj_succ, Z.pow_succ_r by lia.
    rewrite <- Z.mul_assoc, T_shift.
    replace (multiplier x * (2^Z.of_nat n*u)) with
       (2^Z.of_nat n*(multiplier x*u)) by ring.
    rewrite IH. cbn [slope]. ring.
Qed.

Lemma block (g : A5) r w :
  lookup (key (proj1_sig g)) constants = (r,w) ->
  0 <= r < 2^59 /\ 0 <= w /\
  forall i t, iterate 59 (r + 2^59*t + d i) =
              (w + 3^34*t) + d (proj1_sig g i).
Proof.
  intro H. pose proof (table_ok g) as Ht.
  unfold check_key in Ht. rewrite H in Ht.
  repeat rewrite andb_true_iff in Ht.
  destruct Ht as [[[Hr Hmax] Hw] Hi].
  apply Z.leb_le in Hr. apply Z.ltb_lt in Hmax. apply Z.leb_le in Hw.
  split; [tauto|]. split; [assumption|]. intros i t.
  pose proof (proj1 (forallb_forall _ _) Hi i (in_states i)) as E.
  apply andb_true_iff in E as [Hv Hm].
  apply Z.eqb_eq in Hv. apply Z.eqb_eq in Hm.
  replace (r+2^59*t+d i) with (r+d i+2^59*t) by ring.
  replace 59%Z with (Z.of_nat 59) by reflexivity. rewrite shift.
  rewrite Hv, Hm. ring.
Qed.

(* 3. Modular arithmetic for the two calls to Python's pow(a,-1,m). *)
Lemma inverse_eq b m : 0 < m -> rel_prime b m ->
  exists z, b * inverse b m = 1 + m*z.
Proof.
  intros Hm Hb. unfold inverse.
  destruct (extgcd b m) as [[u v] g] eqn:E.
  pose proof (extgcd_correct b m E) as [H Gcd].
  apply Zgcd_1_rel_prime in Hb. rewrite Hb in Gcd. rewrite Gcd in H.
  cbn [fst]. exists (-v - b*(u/m)).
  rewrite Z.mod_eq by lia. rewrite <- H at 1. ring.
Qed.

Lemma solve_mod b m a : 0 < m -> rel_prime b m ->
  exists z, b * ((a * inverse b m) mod m) = a + m*z.
Proof.
  intros Hm Hb. destruct (inverse_eq b m Hm Hb) as [k H].
  exists (a*k - b*((a*inverse b m)/m)).
  rewrite Z.mod_eq by lia.
  replace (b*(a*inverse b m - m*(a*inverse b m/m))) with
      (a*(b*inverse b m) - m*(b*(a*inverse b m/m))) by ring.
  rewrite H. ring.
Qed.

Lemma solve_unique b m a q z : 0 < m -> rel_prime b m ->
  0 <= q < m -> b*q = a+m*z ->
  (a*inverse b m) mod m = q.
Proof.
  intros Hm Hb Hq H. destruct (inverse_eq b m Hm Hb) as [k E].
  symmetry. apply (Z.mod_unique _ _ (q*k - z*inverse b m)); [tauto|].
  replace a with (b*q - m*z) by lia.
  replace ((b*q-m*z)*inverse b m) with
    (q*(b*inverse b m)-m*(z*inverse b m)) by ring.
  rewrite E. ring.
Qed.

Definition steps (gs : list A5) := (59 * length gs)%nat.
Definition N (gs : list A5) := 2^Z.of_nat (steps gs).
Lemma N_pos gs : 0 < N gs.
Proof. unfold N. apply Z.pow_pos_nonneg; lia. Qed.

Lemma steps_cons g gs : steps (g::gs) = (59 + steps gs)%nat.
Proof. unfold steps. cbn [length]. lia. Qed.

Lemma N_cons g gs : N (g::gs) = 2^59 * N gs.
Proof.
  unfold N. rewrite steps_cons, Nat2Z.inj_add, Z.pow_add_r by lia.
  reflexivity.
Qed.

Lemma coprime b gs : rel_prime b 2 -> rel_prime b (2*N gs).
Proof.
  intro H. apply rel_prime_mult; [assumption|].
  unfold N. induction (steps gs) as [|n IH].
  - change (rel_prime b 1). apply rel_prime_sym, rel_prime_1.
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    apply rel_prime_mult; assumption.
Qed.

(* 4. Every nonnegative lift of the packed residue works on all five
   inputs, with one common even anchor at the end. *)
Definition runs (gs : list A5) (x : Z) :=
  exists v, 0 <= v /\ v mod 2 = 0 /\
    forall i, iterate (steps gs) (x+d i) = v + d (G gs i).

Lemma blocks_ok gs a m : pack_blocks gs = (a,m) ->
  m = 2*N gs /\ 0 <= a < m /\
  forall t, 0 <= t -> runs gs (a+m*t).
Proof.
  revert a m. induction gs as [|g gs IH]; intros a m E.
  - cbn [pack_blocks] in E. inversion E; subst a m.
    split; [reflexivity|]. split; [lia|].
    intros t Ht. exists (2*t). split; [lia|]. split.
    + rewrite Z.mul_comm. apply Z.mod_mul. lia.
    + intros i. reflexivity.
  - cbn [pack_blocks] in E.
    destruct (pack_blocks gs) as [a' m'] eqn:Ep.
    destruct (lookup (key (proj1_sig g)) constants) as [r w] eqn:Ek.
    destruct (IH a' m' ltac:(reflexivity)) as [Em [Ha IHrun]].
    destruct (block g r w Ek) as [Hr [Hw Hb]].
    set (h := ((a'-w)*inverse (3^34) m') mod m') in *.
    apply pair_equal_spec in E as [Ea Emul]. subst a m.
    assert (Hm : 0 < m') by lia.
    assert (Hh : 0 <= h < m') by (apply Z.mod_pos_bound; lia).
    split.
    + rewrite N_cons, Em. ring.
    + split; [lia|]. intros t Ht.
      assert (C : rel_prime (3^34) m').
      { rewrite Em. apply coprime, Zgcd_1_rel_prime. reflexivity. }
      destruct (solve_mod (3^34) m' (a'-w) Hm C) as [z Hz].
      fold h in Hz.
      assert (Hz0 : 0 <= z).
      { destruct (Z_lt_ge_dec z 0); [|lia].
        assert (m'*z <= -m') by nia. lia. }
      destruct (IHrun (z+3^34*t) ltac:(lia)) as [v [Hv [Hpar Hend]]].
      exists v. split; [assumption|]. split; [assumption|]. intro i.
      rewrite steps_cons, iter_add.
      replace (r+2^59*h + m'*2^59*t) with (r+2^59*(h+m'*t)) by ring.
      rewrite Hb.
      replace (w + 3^34*(h+m'*t)) with (a'+m'*(z+3^34*t)) by
        (rewrite (Z.mul_add_distr_l (3^34)), Hz; ring).
      apply Hend.
Qed.

Lemma runs_of_mod gs a m x :
  pack_blocks gs = (a,m) -> 0 <= x -> x mod m = a -> runs gs x.
Proof.
  intros E Hx Hmod. destruct (blocks_ok gs a m E) as [_ [Ha Run]].
  specialize (Run (x/m) (Z.div_pos x m Hx ltac:(lia))).
  rewrite <- Hmod, Z.mod_eq in Run by lia.
  replace (x-m*(x/m)+m*(x/m)) with x in Run by ring. exact Run.
Qed.

(* 5. The six-step prefix. Every row gives the prescribed residue. *)
Lemma prefix_row b c : In (b,c) prefixes ->
  0 <= b < 64 /\ 0 <= c < 9 /\ iterate 6 b = c /\ slope 6 b = 9.
Proof.
  cbn [prefixes In]. intros [H|[H|[H|[H|[H|[H|H]]]]]]; try contradiction;
    inversion H; subst; repeat split; try reflexivity; lia.
Qed.

Lemma prefix_sound gs a m x :
  pack_blocks gs = (a,m) ->
  In x (map (candidate a m) prefixes) ->
  0 <= iterate 6 x /\ iterate 6 x mod m = a.
Proof.
  intros E H. destruct (blocks_ok gs a m E) as [Em [Ha _]].
  apply in_map_iff in H as [[b c] [<- Hr]].
  destruct (prefix_row b c Hr) as [_ [Hc [Hb Hs]]].
  assert (C : rel_prime 9 m).
  { rewrite Em. apply coprime, Zgcd_1_rel_prime. reflexivity. }
  destruct (solve_mod 9 m (a-c) ltac:(lia) C) as [z Hz].
  cbn [candidate].
  set (q := ((a-c)*inverse 9 m) mod m) in *.
  assert (Hq : 0 <= q < m) by (apply Z.mod_pos_bound; lia).
  replace (64*q+b) with (b+2^Z.of_nat 6*q) by
    (replace (2^Z.of_nat 6) with 64 by reflexivity; ring).
  rewrite shift, Hb, Hs. split; [lia|].
  symmetry. apply (Z.mod_unique _ _ z); lia.
Qed.

Lemma fits_iff l x : fits l x = true <-> has_bits l x.
Proof. unfold fits, has_bits. rewrite andb_true_iff, Z.leb_le, Z.ltb_lt. tauto. Qed.

Lemma bits_interval gs x :
  has_bits (L gs) x <-> 32*N gs <= x < 64*N gs.
Proof.
  unfold has_bits, L, N, steps.
  rewrite Nat2Z.inj_add.
  replace (Z.of_nat (59*length gs) + Z.of_nat 6 - 1)
    with (5 + Z.of_nat (59*length gs)) by lia.
  rewrite (Z.add_comm _ (Z.of_nat 6)), !Z.pow_add_r by lia.
  reflexivity.
Qed.

(* For N = 2*s, first place two adjacent representatives a+z*m
   and a+(z+1)*m in [9*s,18*s). At most one is divisible by 3. *)
Lemma choose_y s m a :
  0 < s -> m = 4*s -> 0 <= a < m -> m mod 3 <> 0 ->
  exists z, 9*s <= a+m*z < 18*s /\ (a+m*z) mod 3 <> 0.
Proof.
  intros Hs Hm Ha H3.
  assert (Hpair : exists z, 9*s <= a+m*z /\ a+m*z + m < 18*s).
  { destruct (Z_lt_ge_dec a s).
    - exists 3. lia.
    - exists 2. lia. }
  destruct Hpair as [z [Hlo Hhi]].
  destruct (Z.eq_dec ((a+m*z) mod 3) 0) as [E|E].
  - exists (z+1). replace (a+m*(z+1)) with (a+m*z + m) by ring.
    split; [lia|]. rewrite Z.add_mod, E, Z.add_0_l, Z.mod_mod by lia.
    exact H3.
  - exists z. split; [lia|assumption].
Qed.

Lemma prefix_cover y : y mod 3 <> 0 -> exists b, In (b,y mod 9) prefixes.
Proof.
  intro H. pose proof (Z.mod_pos_bound y 9 ltac:(lia)).
  pose proof (Z.mod_pos_bound y 3 ltac:(lia)).
  pose proof (Z.div_mod y 3 ltac:(lia)). pose proof (Z.div_mod y 9 ltac:(lia)).
  assert (Hc : y mod 9 = 1 \/ y mod 9 = 2 \/ y mod 9 = 4 \/
               y mod 9 = 5 \/ y mod 9 = 7 \/ y mod 9 = 8) by lia.
  destruct Hc as [->|[->|[->|[->|[->| ->]]]]];
    [exists 4|exists 8|exists 24|exists 34|exists 49|exists 48];
    cbn [prefixes In]; auto 8.
Qed.

Lemma prefix_exists gs a m : pack_blocks gs = (a,m) ->
  exists x, In x (map (candidate a m) prefixes) /\ fits (L gs) x = true.
Proof.
  intro E. destruct (blocks_ok gs a m E) as [Em [Ha _]].
  destruct gs as [|g gs].
  - cbn [pack_blocks] in E. inversion E; subst.
    exists 48. split; [vm_compute; tauto|reflexivity].
  - assert (Heven : exists s, 0 < s /\ N (g::gs) = 2*s).
    { exists (2^58 * N gs). rewrite N_cons. pose proof (N_pos gs). lia. }
    destruct Heven as [s [Hs HN]].
    assert (C : rel_prime 9 m).
    { rewrite Em. apply coprime, Zgcd_1_rel_prime. reflexivity. }
    assert (H3 : m mod 3 <> 0).
    { apply Zrel_prime_neq_mod_0; [lia|]. apply rel_prime_sym.
      rewrite Em. apply coprime, Zgcd_1_rel_prime. reflexivity. }
    destruct (choose_y s m a Hs ltac:(lia) Ha H3) as [z [Hy Hnz]].
    set (y := a+m*z) in *.
    destruct (prefix_cover y Hnz) as [b Hb].
    destruct (prefix_row _ _ Hb) as [Hbb [Hc _]].
    pose proof (Z.div_mod y 9 ltac:(lia)) as Hd.
    assert (Hq : s <= y/9 < 2*s) by lia.
    assert (Eq : 9*(y/9) = a - y mod 9 + m*z) by (unfold y in *; lia).
    exists (candidate a m (b,y mod 9)). split.
    + apply in_map. exact Hb.
    + apply fits_iff, bits_interval. cbn [candidate].
      rewrite (solve_unique 9 m (a - y mod 9) (y/9) z ltac:(lia) C ltac:(lia) Eq).
      lia.
Qed.

Theorem prefix_returns gs a m : pack_blocks gs = (a,m) ->
  find (fits (L gs)) (map (candidate a m) prefixes) = Some (pack_seed gs) /\
  has_bits (L gs) (pack_seed gs) /\ runs gs (iterate 6 (pack_seed gs)).
Proof.
  intro E. unfold pack_seed. rewrite E.
  destruct (find (fits (L gs)) (map (candidate a m) prefixes)) as [x|] eqn:Ex.
  - apply find_some in Ex as [Hx Hfits].
    split; [reflexivity|]. split; [apply fits_iff; assumption|].
    destruct (prefix_sound _ _ _ _ E Hx) as [Hpos Hmod].
    apply (runs_of_mod _ _ _ _ E Hpos Hmod).
  - destruct (prefix_exists _ _ _ E) as [x [Hin Hfit]].
    pose proof (find_none _ _ Ex x Hin). congruence.
Qed.

Example empty_seed : pack_seed [] = 48 /\ iterate 6 (pack_seed []) = 8.
Proof. vm_compute. split; reflexivity. Qed.

Theorem pack_seed_correct : pack_seed_statement.
Proof.
  unfold pack_seed_statement. intro gs. cbv zeta.
  change (59 * length gs + 6)%nat with (L gs).
  destruct (pack_blocks gs) as [a m] eqn:E.
  destruct (prefix_returns _ _ _ E) as [_ [Hlen [v [Hv [Hpar Hend]]]]].
  split; [exact Hlen|].
  assert (Hy : iterate (L gs) (pack_seed gs) = v + d (G gs zero)).
  { replace (L gs) with (6 + steps gs)%nat by (unfold L, steps; lia).
    rewrite iter_add. specialize (Hend zero).
    change (iterate (steps gs) (iterate 6 (pack_seed gs) + 0) = v + d (G gs zero)) in Hend.
    rewrite Z.add_0_r in Hend. exact Hend. }
  split; [exists v; tauto|]. rewrite Hy.
  intros [->| ->].
  - change ((v+0) mod 2 = 0). rewrite Z.add_0_r. assumption.
  - change ((v+1) mod 2 = 1). rewrite Z.add_mod, Hpar by lia. reflexivity.
Qed.

Print Assumptions pack_seed_correct.

(* A concrete check of the composition order and Python's first-fit rule.
   In cycle notation these are (0 1 2) and (0 4 3). *)
Module TwoBlocks.
Definition first : A5.
Proof.
  refine (exist _ (tperm one two * tperm zero one)%g _).
  rewrite odd_permM, !odd_tperm. reflexivity.
Defined.
Definition second : A5.
Proof.
  refine (exist _ (tperm four three * tperm zero four)%g _).
  rewrite odd_permM, !odd_tperm. reflexivity.
Defined.

Example two_blocks :
  G [first;second] zero = one /\
  G [second;first] zero = four /\
  pack_seed [first;second] = 14397311254004626106917211613705858801 /\
  iterate 124 (pack_seed [first;second]) = 1694531949976054990602676996380263.
Proof.
  assert (K1 : key (proj1_sig first) = (1 :: 2 :: 0 :: 3 :: 4 :: nil)%nat).
  { unfold first, key, states. cbn [map proj1_sig].
    rewrite !permM. unfold tperm. rewrite !permE. reflexivity. }
  assert (K2 : key (proj1_sig second) = (4 :: 1 :: 2 :: 0 :: 3 :: nil)%nat).
  { unfold second, key, states. cbn [map proj1_sig].
    rewrite !permM. unfold tperm. rewrite !permE. reflexivity. }
  cbn [G].
  split; [unfold first, second; cbn [proj1_sig]; rewrite !permM; unfold tperm; rewrite !permE; reflexivity|].
  split; [unfold first, second; cbn [proj1_sig]; rewrite !permM; unfold tperm; rewrite !permE; reflexivity|].
  unfold pack_seed. cbn [pack_blocks]. rewrite K1, K2.
  vm_compute. split; reflexivity.
Qed.
End TwoBlocks.
