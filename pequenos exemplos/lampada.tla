---- MODULE lampada ----


(* --algorithm lampada

variables 
    estado = "desligada";

define
    EstadoValido == estado \in {"ligada", "desligada"}
end define;

begin
    Alternar:
        while TRUE do
            if estado = "desligada" then 
                estado := "meia-luz"
            else 
                estado := "desligada";
            end if;
        end while;

end algorithm; *)
\* BEGIN TRANSLATION (chksum(pcal) = "5e372bd6" /\ chksum(tla) = "e76fae6d")
VARIABLE estado

(* define statement *)
EstadoValido == estado \in {"ligada", "desligada"}


vars == << estado >>

Init == (* Global variables *)
        /\ estado = "desligada"

Next == IF estado = "desligada"
           THEN /\ estado' = "meia-luz"
           ELSE /\ estado' = "desligada"

Spec == Init /\ [][Next]_vars

\* END TRANSLATION 

====

