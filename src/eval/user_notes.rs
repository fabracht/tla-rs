//! What a run tells the user besides its result, such as a limit of the check.

use std::cell::RefCell;

thread_local! {
    static NOTES: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
}

pub(crate) fn note_for_user(message: String) {
    NOTES.with_borrow_mut(|notes| {
        if !notes.contains(&message) {
            notes.push(message);
        }
    });
}

pub(crate) fn reset_user_notes() {
    NOTES.take();
}

/// The warnings of the run that ended last, for every entry point to show.
pub fn run_warnings() -> Vec<String> {
    let mut warnings = super::bounded_integer_warnings();
    NOTES.with_borrow(|notes| warnings.extend(notes.iter().cloned()));
    warnings
}
