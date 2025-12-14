From HighSchoolGeometry Require Export isocele.
From HighSchoolGeometry Require Export cercle.
From HighSchoolGeometry Require Export angles_vecteurs.

Set Implicit Arguments.
Unset Strict Implicit.
(* somme_triangle *)
(* mesure_mod_deuxpi *) 
(* angle_nul *)
Search isocele.

Lemma eq_implies_opeq:
  forall A B C D E F G H: PO,  
  A <> B -> 
  C <> D -> 
  E <> F ->
  G <> H ->
  cons_AV (vec A B) (vec C D) = cons_AV (vec E F) (vec G H) ->
  opp (cons_AV (vec A B) (vec C D)) = opp (cons_AV (vec E F) (vec G H)).
Proof.
  intros.
  rewrite def_opp; auto.
  rewrite def_opp; auto.
  apply permute_angles; auto.
Qed.

Lemma plus_opp2:
  forall a b c d : AV, plus (plus a b) (plus c d) = plus (plus a c) (plus b d).
Proof.
  intros.
  mes a.
  mes b.
  mes c.
  mes d.
  Search R.
  replace (x + x0 + (x1 + x2)) with (x + x1 + (x0 + x2)).
  auto with geo.
  ring_simplify.
  reflexivity.
Qed.

Theorem circumscribed_triangle_angles: 
  forall O A B C: PO,
      A <> O /\
      B <> O /\
      C <> O /\
      A <> B /\
      A <> C /\
      B <> C /\
      circonscrit O A B C ->
      cons_AV (vec B O) (vec C O) = double_AV (cons_AV (vec A B) (vec A C)).
Proof.
  intros.
  destruct H, H0, H1, H2, H3, H4.
  destruct H5. 
  replace (cons_AV (vec B O) (vec C O)) with (plus (cons_AV (vec B O) (vec A O)) (cons_AV (vec A O) (vec C O))); auto.
  Search isocele_angles_base.
Search somme_triangle.
Search angle_triangle.
  rewrite <- angle_oppu_oppv; auto.
  rewrite <- (angle_triangle (A:=B) (B:=A) (C:=O)); auto.
  replace (cons_AV (vec A O) (vec C O)) with (cons_AV (vec O A) (vec O C)).
  rewrite <- (angle_triangle (A:=A) (B:=C) (C:=O)); auto. 
  replace (cons_AV (vec C A) (vec C O)) with (cons_AV (vec A O) (vec A C)); auto.
  replace (cons_AV (vec B O) (vec B A)) with (cons_AV (vec A B) (vec A O)); auto.
  replace (plus (cons_AV (vec A C) (vec A O)) (cons_AV (vec C O) (vec C A))) with (double_AV (cons_AV (vec A C) (vec A O))); auto.
  replace (plus (cons_AV (vec B A) (vec B O)) (cons_AV (vec A O) (vec A B))) with (double_AV (cons_AV (vec A O) (vec A B))); auto.
  rewrite <- double_opp; auto.
  rewrite <- double_opp; auto.
  rewrite <- plus_opp2.
  replace (opp (cons_AV (vec A O) (vec A B))) with (cons_AV (vec A B) (vec A O)). 
  replace (opp (cons_AV (vec A C) (vec A O))) with (cons_AV (vec A O) (vec A C)). 
   Search Chasles.
  rewrite (double_Chasles (A:=A) (B:=B) (C:=A) (D:=O) (E:=A) (F:=C));auto.
  Search deuxpi.
  rewrite <- add_mes_compatible; auto.
  replace (pi + pi) with deuxpi; auto.
  rewrite pi_plus_pi.
  rewrite <- plus_commutative.
  rewrite plus_angle_zero.
  reflexivity.
  replace (opp (cons_AV (vec A C) (vec A B))) with (cons_AV (vec A B) (vec A C));auto.
  symmetry; apply def_opp; auto.
  symmetry; apply def_opp; auto.
  symmetry; apply def_opp; auto.
  apply isocele_angles_base in H5; auto.
  apply eq_implies_opeq in H5; auto.
  rewrite def_opp in H5; auto.
  rewrite def_opp in H5; auto.
  rewrite -> H5.
  unfold double_AV.
  reflexivity.
  apply isocele_angles_base in H6; auto.
  rewrite -> H6.
  unfold double_AV.
  reflexivity.
  apply isocele_angles_base; auto.
  assert (Z:=isocele_angles_base (A:=O) (B:=A) (C:=C)).
  apply eq_implies_opeq in Z; auto.
  rewrite def_opp in Z; auto.
  rewrite def_opp in Z; auto.
  rewrite <- angle_oppu_oppv; auto.
  apply Chasles; auto.
Qed.

