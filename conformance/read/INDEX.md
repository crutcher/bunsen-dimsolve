* [pad](pad/) - A contract's name, label and description, which the solve never reads
* [integers](integers/) - Integers as YAML 1.2 reads them, where a YAML 1.1 reader differs
* [name_rules](name_rules/) - Names are lowercase snake_case, and never a reserved word
* [long_label](long_label/) - A name with a capital, a label too long, and a description that isn't text
* [control_characters](control_characters/) - A reserved name, and a label and a description with control characters
* [malformed_positions](malformed_positions/) - A problem in each kind of position, each reported at its path
* [malformed_terms](malformed_terms/) - Every term of an expression is checked, inside a term with a problem too
* [membership_keys](membership_keys/) - Membership words that aren't strings, and a `let` map with no `domain`
* [numbers_past_bound](numbers_past_bound/) - A number written past 2⁵³ − 1 is refused when read
* [integer_past_limit](integer_past_limit/) - An unquoted integer past 2⁵³ − 1 is a YAML problem for the whole case
* [duplicate_key](duplicate_key/) - A key written twice is a YAML problem, and nothing else in the case is read
